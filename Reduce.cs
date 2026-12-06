/* Reduce.cs  -  四色定理 633 个构型的可约性检查程序（C# 版）
 * ============================================================
 * 由 RSST 官方发布的 reduce.c（Copyright 1995，作者 N. Robertson、
 * D.P. Sanders、P.D. Seymour、R. Thomas；授权用于学术研究）转写而来。
 * 算法核心、函数划分、数据结构与判定流程均与 C 版逐一对应，仅改为
 * C# 语言实现（指针数组改为数组引用，ref 参数承载可变的计数/位标）。
 *
 * 判定结果：
 *   D-reducible        - 直接通过 Kempe 链换色判定可约；
 *   Contract confirmed - 本身不可 D-约，但给定的合同(contract)通过验证。
 *
 * 编译： dotnet build -c Release
 * 运行： dotnet run -c Release -- unavoidable.conf
 *    （不带参数时默认读取 unavoidable.conf）
 * ============================================================ */

using Newtonsoft.Json;
using Reduce.Properties;
using System;
using System.Collections.Generic;
using System.IO;
using System.Text;
using System.Text.Json.Serialization;

namespace Reduce;

public record Graph
{
    public const int VERTS = 27;   /* max number of vertices in a free completion + 1 */
    public const int DEG = 13;     /* max degree of a vertex in a free completion + 1 */
    public const int EDGES = 62;   /* max number of edges in a free completion + 1    */
    public const int MAXRING = 14; /* max ring-size */

    public string Name;
    public int[] Parameters = new int[4];
    public int[] Contract = new int[9];
    public int[,] Adjacency = new int[0, 0];
    public List<int[]> Coordinates = [];

    public int[,] ToData()
    {
        var data = new int[VERTS, DEG];

        return data;
    }
}
internal static class Program
{

    /* ---- 结果统计 ---- */
    private static int DreducibleCount = 0;
    private static int NotDreducibleCount = 0;
    private static int ContractCount = 0;

    private static readonly int[] SiMatchNumbers =
    [
        0, 0, 1, 3, 10, 30, 95, 301, 980, 3228,
        10797, 36487, 124542, 428506, 1485003
    ];

    private static int[,] CreateGraph() => new int[Graph.VERTS, Graph.DEG];

    private static int[,] CreateAngles() => new int[Graph.EDGES, 5];

    private static int[,] CreateEdges() => new int[Graph.EDGES, Graph.EDGES];

    private static void ConvertToJson(string fn)
    {
        var gs = new List<Graph>();
        using var reader = new StreamReader(fn);
        Graph? g = null;
        while (null != (g = ReadGraph(reader)))
        {
            gs.Add(g);
        }
        using var _writer = new StreamWriter(fn + ".json");
        JsonSerializer.Create(
            new JsonSerializerSettings()
            {
                Formatting = Formatting.Indented
            }
            ).Serialize(_writer, gs);
    }
    private static List<Graph> ReadConfig(string fn)
    {
        var gs = new List<Graph>();
        using var reader = new StreamReader(fn);
        Graph? g = null;
        while (null != (g = ReadGraph(reader)))
        {
            gs.Add(g);
        }
        return gs;
    }
    private static List<Graph> ReadJson(string fn)
    {
        using var reader = new StreamReader(fn);
        return JsonSerializer.CreateDefault().Deserialize(reader, typeof(List<Graph>))
            as List<Graph>;
    }

    private static int Main(string[] args)
    {
        int ring, nlive, ncodes, i, nchar, count;
        var power = new int[17];
        var contract = new int[Graph.EDGES + 1];
        var angle = CreateAngles();
        var diffangle = CreateAngles();
        var sameangle = CreateAngles();
        byte[] live, real;
        var fn = args.Length < 1 ? "" : args[0];
        List<Graph> gs;
        if (Path.GetExtension(fn).Equals(".conf", StringComparison.CurrentCultureIgnoreCase))
        {
            gs = ReadConfig(fn);
        }
        else if(Path.GetExtension(fn).Equals(".conf", StringComparison.CurrentCultureIgnoreCase))
        {
            gs = ReadJson(fn);
        }
        else
        {
            gs = JsonSerializer.Create().Deserialize(
                    new StringReader(
                        Resources.UnavoidableJson), 
                        typeof(List<Graph>)
                    ) as List<Graph>;
        }

        power[1] = 1;
        for (i = 2; i < 17; i++)
            power[i] = 3 * power[(i - 1)];

        ncodes = (power[Graph.MAXRING] + 1) / 2;
        live = new byte[ncodes];
        nchar = SiMatchNumbers[Graph.MAXRING] / 8 + 2;
        real = new byte[nchar];

        for (count = 0; count < gs.Count; count++)
        {
            var graph = gs[count].ToData();

            Console.WriteLine("\n\n========== Configuration #{0} ==========", count + 1);
            Console.Out.Flush();

            FindAngles(graph, angle, diffangle, sameangle, contract);
            ring = graph[0, 1];
            if (ring > Graph.MAXRING)
            {
                Console.WriteLine($"Ring-size bigger than {Graph.MAXRING}");
                Environment.Exit(43);
            }
            ncodes = (power[ring] + 1) / 2;
            for (i = 0; i < ncodes; i++)
                live[i] = 1;
            nlive = FindLive(live, ncodes, angle, power, graph[0, 2]);

            nchar = SiMatchNumbers[ring] / 8 + 1;
            for (i = 0; i <= nchar; i++)
                real[i] = 255;

            do
            {
                TestMatches(ring, real, power, live, nchar);
            }
            while (UpdateLive(live, ncodes, ref nlive) != 0);

            CheckContract(live, nlive, diffangle, sameangle, contract, power);
        }

        Console.WriteLine("\n\n==================== Summary ====================");
        Console.WriteLine($"  Configurations checked            : {count}");
        Console.WriteLine($"  D-reducible (direct)              : {DreducibleCount}");
        Console.WriteLine($"  Not D-reducible, contract checked : {NotDreducibleCount}");
        Console.WriteLine($"  Contracts confirmed               : {ContractCount}");
        Console.WriteLine("=================================================");
        Console.WriteLine($"Reducibility of {count} configurations verified");
        return 0;
    }

    /* This generates all balanced signed matchings, and for each one, tests
     * whether all associated colourings belong to "live". It writes the
     * answers in the bits of the characters of "real". */
    private static void TestMatches(int ring, byte[] real, int[] power, byte[] live, int nchar)
    {
        int a, b, n, nreal, realterm;
        var interval = new int[10];
        var weight = new int[8][];
        var matchweight = new int[16][][];
        int[] mw;
        byte bit;

        for (int x = 0; x < 16; x++)
        {
            matchweight[x] = new int[16][];
            for (int y = 0; y < 16; y++)
                matchweight[x][y] = new int[4];
        }

        nreal = 0;
        bit = 1;
        realterm = 0;

        /* First, the matchings not incident with the last ring edge */
        for (a = 2; a <= ring; a++)
        {
            for (b = 1; b < a; b++)
            {
                mw = matchweight[a][b];
                mw[0] = 2 * (power[a] + power[b]);
                mw[1] = 2 * (power[a] - power[b]);
                mw[2] = power[a] + power[b];
                mw[3] = power[a] - power[b];
            }
        }
        for (a = 2; a < ring; a++)
        {
            for (b = 1; b < a; b++)
            {
                n = 0;
                weight[1] = matchweight[a][b];
                if (b >= 3)
                {
                    n = 1;
                    interval[1] = 1;
                    interval[2] = b - 1;
                }
                if (a >= b + 3)
                {
                    n++;
                    interval[(2 * n - 1)] = b + 1;
                    interval[(2 * n)] = a - 1;
                }
                Augment(n, interval, 1, weight, matchweight, live, real, ref nreal,
                    ring, 0, 0, ref bit, ref realterm, nchar);
            }
        }
        /* now, the matchings using an edge incident with "ring" */
        for (a = 2; a <= ring; a++)
        {
            for (b = 1; b < a; b++)
            {
                mw = matchweight[a][b];
                mw[0] = power[a] + power[b];
                mw[1] = power[a] - power[b];
                mw[2] = -power[a] - power[b];
                mw[3] = -power[a] - 2 * power[b];
            }
        }
        for (b = 1; b < ring; b++)
        {
            n = 0;
            weight[1] = matchweight[ring][b];
            if (b >= 3)
            {
                n = 1;
                interval[1] = 1;
                interval[2] = b - 1;
            }
            if (ring >= b + 3)
            {
                n++;
                interval[(2 * n - 1)] = b + 1;
                interval[(2 * n)] = ring - 1;
            }
            Augment(n, interval, 1, weight, matchweight, live, real, ref nreal,
                ring, (power[(ring + 1)] - 1) / 2, 1, ref bit, ref realterm, nchar);
        }

        Console.WriteLine($"               {nreal}");
        Console.Out.Flush();
    }

    /* Finds all matchings such that every match is from one of the given
     * intervals. For each such matching it examines all signings of it, and
     * adjusts the corresponding entries in "real" and "live". */
    private static void Augment(int n, int[] interval, int depth, int[][] weight,
        int[][][] matchweight, byte[] live, byte[] real, ref int pnreal, int ring,
        int basecol, int on, ref byte pbit, ref int prealterm, int nchar)
    {
        int h, i, j, r, newn, lower, upper;
        var newinterval = new int[10];

        CheckReality(depth, weight, live, real, ref pnreal, ring, basecol, on,
            ref pbit, ref prealterm, nchar);
        depth++;
        for (r = 1; r <= n; r++)
        {
            lower = interval[(2 * r - 1)];
            upper = interval[(2 * r)];
            for (i = lower + 1; i <= upper; i++)
                for (j = lower; j < i; j++)
                {
                    weight[depth] = matchweight[i][j];
                    for (h = 1; h < 2 * r - 1; h++)
                        newinterval[h] = interval[h];
                    newn = r - 1;
                    if (j > lower + 1)
                    {
                        newn++;
                        newinterval[h] = lower; h++;
                        newinterval[h] = j - 1; h++;
                    }
                    if (i > j + 1)
                    {
                        newn++;
                        newinterval[h] = j + 1; h++;
                        newinterval[h] = i - 1; h++;
                    }
                    Augment(newn, newinterval, depth, weight, matchweight, live, real,
                        ref pnreal, ring, basecol, on, ref pbit, ref prealterm, nchar);
                }
        }
    }

    /* For a given matching M, it runs through all signings, and checks which
     * of them have the property that all associated colourings belong to
     * "live". It writes the answers into bits of "real". */
    private static void CheckReality(int depth, int[][] weight, byte[] live, byte[] real,
        ref int pnreal, int ring, int basecol, int on, ref byte pbit,
        ref int prealterm, int nchar)
    {
        int i, k, col, parity, nbits, left;
        var choice = new int[8];

        nbits = 1 << (depth - 1);
        /* k will run through all subsets of M minus the first match */
        for (k = 0; k < nbits; k++, pbit = unchecked((byte)(pbit << 1)))
        {
            if (pbit == 0)
            {
                pbit = 1;
                prealterm++;
                if (prealterm > nchar)
                {
                    Console.WriteLine($"More than {nchar + 1} entries in real are needed");
                    Environment.Exit(32);
                }
            }
            if ((pbit & real[prealterm]) == 0)
                continue;
            col = basecol;
            parity = ring & 1;
            for (i = 1, left = k; i < depth; i++, left >>= 1)
            {
                if ((left & 1) != 0)
                {
                    parity ^= 1;
                    choice[i] = weight[i][1];
                    col += weight[i][3];
                }
                else
                {
                    choice[i] = weight[i][0];
                    col += weight[i][2];
                }
            }
            if (parity != 0)
            {
                choice[depth] = weight[depth][1];
                col += weight[depth][3];
            }
            else
            {
                choice[depth] = weight[depth][0];
                col += weight[depth][2];
            }
            if (StillReal(col, choice, depth, live, on) == 0)
                real[prealterm] ^= pbit;
            else
                pnreal++;
        }
    }

    /* Given a signed matching, this checks if all associated colourings are in
     * "live", and, if so, records that fact on the bits of the corresponding
     * entries of "live". */
    private static int StillReal(int col, int[] choice, int depth, byte[] live, int on)
    {
        var sum = new int[64];
        var twisted = new int[64];
        var untwisted = new int[64];
        int mark, i, j, twopower, b, c;
        int ntwisted = 0, nuntwisted = 0;

        if (col < 0)
        {
            if (live[-col] == 0)
                return 0;
            twisted[ntwisted] = -col;
            ntwisted++;
            sum[0] = col;
        }
        else
        {
            if (live[col] == 0)
                return 0;
            untwisted[nuntwisted] = col;
            nuntwisted++;
            sum[0] = col;
        }
        for (i = 2, twopower = 1, mark = 1; i <= depth; i++, twopower <<= 1)
        {
            c = choice[i];
            for (j = 0; j < twopower; j++, mark++)
            {
                b = sum[j] - c;
                if (b < 0)
                {
                    if (live[(-b)] == 0)
                        return 0;
                    twisted[ntwisted] = -b; ntwisted++;
                    sum[mark] = b;
                }
                else
                {
                    if (live[b] == 0)
                        return 0;
                    untwisted[nuntwisted] = b;
                    nuntwisted++;
                    sum[mark] = b;
                }
            }
        }

        /* We mark the corresponding entry of "live" by theta */
        if (on != 0)
        {
            for (i = 0; i < ntwisted; i++)
                live[twisted[i]] |= 8;
            for (i = 0; i < nuntwisted; i++)
                live[untwisted[i]] |= 4;
        }
        else
        {
            for (i = 0; i < ntwisted; i++)
                live[twisted[i]] |= 2;
            for (i = 0; i < nuntwisted; i++)
                live[untwisted[i]] |= 2;
        }
        return 1;
    }

    /* runs through "live" to see which colourings still have signed matchings
     * sitting on all three pairs of colour classes, and updates "live".
     * returns 1 if nlive got smaller and stayed > 0, and 0 otherwise. */
    private static int UpdateLive(byte[] live, int ncols, ref int p)
    {
        int i, nlive, newnlive;

        nlive = p;
        newnlive = 0;
        if (live[0] > 1)
            live[0] = 15;
        for (i = 0; i < ncols; i++)
        {
            if (live[i] != 15)
                live[i] = 0;
            else
            {
                newnlive++;
                live[i] = 1;
            }
        }
        p = newnlive;
        Console.Write("            {0,9}", newnlive);
        Console.Out.Flush();
        if ((newnlive < nlive) && (newnlive > 0))
            return 1;
        if (newnlive == 0)
        {
            Console.WriteLine("\n\n\n                  ***  D-reducible  ***\n");
            DreducibleCount++;
        }
        else
        {
            Console.WriteLine("\n\n\n                ***  Not D-reducible  ***");
            NotDreducibleCount++;
        }
        return 0;
    }

    /* Numbers edges from 1 up, so that each edge has as many later edges in
     * triangles as possible; the ring edges are first. */
    private static void Strip(int[,] graph, int[,] edgeno)
    {
        int d, h, u, v, w, x, verts, ring, term, maxint, maxes;
        int inter, maxdeg, first, previous;
        int best = 0;
        var max = new int[Graph.VERTS];
        var done = new int[Graph.VERTS];
        var grav = new int[graph.GetLength(1)];

        for (u = 1; u < Graph.VERTS; u++)
            for (v = 1; v < Graph.VERTS; v++)
                edgeno[u, v] = 0;
        verts = graph[0, 0];
        ring = graph[0, 1];
        for (v = 1; v <= ring; v++)
        {
            u = (v > 1) ? v - 1 : ring;
            edgeno[u, v] = v;
            edgeno[v, u] = v;
        }
        for (v = 1; v <= verts; v++)
            done[v] = 0;
        term = 3 * (verts - 1) - ring;
        for (x = ring + 1; x <= verts; x++)
        {
            /* find all interior vertices meeting the done ones in an interval */
            maxint = 0;
            maxes = 0;
            for (v = ring + 1; v <= verts; v++)
            {
                if (done[v] != 0)
                    continue;
                var t = new int[graph.GetLength(1)];
                for (int k = 0; k < t.Length; k++)
                    t[k] = graph[v, k];

                inter = InInterval(t, done);
                if (inter > maxint)
                {
                    maxint = inter;
                    maxes = 1;
                    max[1] = v;
                }
                else if (inter == maxint)
                {
                    maxes++;
                    max[maxes] = v;
                }
            }
            /* choose the one of maximum degree */
            maxdeg = 0;
            for (h = 1; h <= maxes; h++)
            {
                d = graph[max[h], 0];
                if (d > maxdeg)
                {
                    maxdeg = d;
                    best = max[h];
                }
            }

            for (int k = 0; k < grav.Length; k++)
                grav[k] = graph[best, k];

            d = grav[0];
            first = 1;
            previous = done[grav[d]];
            while ((previous != 0) || (done[grav[first]] == 0))
            {
                previous = done[grav[first]];
                first++;
                if (first > d)
                {
                    first = 1;
                    break;
                }
            }
            h = first;
            while (done[grav[h]] != 0)
            {
                edgeno[best, grav[h]] = term;
                edgeno[grav[h], best] = term;
                term--;
                if (h == d)
                {
                    if (first == 1)
                        break;
                    h = 0;
                }
                h++;
            }
            done[best] = 1;
        }

        /* Now list the edges between the interior and the ring */
        for (x = 1; x <= ring; x++)
        {
            maxint = 0;
            for (v = 1; v <= ring; v++)
            {
                if (done[v] != 0)
                    continue;
                u = (v > 1) ? v - 1 : ring;
                w = (v < ring) ? v + 1 : 1;
                inter = 3 * graph[v, 0] + 4 * (done[u] + done[w]);
                if (inter > maxint)
                {
                    maxint = inter;
                    best = v;
                }
            }
            for (int k = 0; k < grav.Length; k++)
            {
                grav[k] = graph[best, k];
            }
            u = (best > 1) ? best - 1 : ring;
            if (done[u] != 0)
            {
                for (h = grav[0] - 1; h >= 2; h--)
                {
                    edgeno[best, grav[h]] = term;
                    edgeno[grav[h], best] = term;
                    term--;
                }
            }
            else
            {
                for (h = 2; h < grav[0]; h++)
                {
                    edgeno[best, grav[h]] = term;
                    edgeno[grav[h], best] = term;
                    term--;
                }
            }
            done[best] = 1;
        }
    }

    /* if grav meets the done vertices in an interval of length >= 1, it returns
     * the length of the interval, and otherwise returns 0 */
    private static int InInterval(int[] grav, int[] done)
    {
        int d, j, first, last, worried, length;

        d = grav[0];
        first = 1;
        while ((first < d) && (done[grav[first]] == 0))
            first++;
        if (first == d)
            return done[grav[d]];
        last = first;
        while ((last < d) && (done[grav[(last + 1)]] != 0))
            last++;
        length = last - first + 1;
        if (last == d)
            return length;
        if (first > 1)
        {
            for (j = last + 2; j <= d; j++)
                if (done[grav[j]] != 0)
                    return 0;
            return length;
        }
        worried = 0;
        for (j = last + 2; j <= d; j++)
        {
            if (done[grav[j]] != 0)
            {
                length++;
                worried = 1;
            }
            else if (worried != 0)
                return 0;
        }
        return length;
    }

    /* fills angle/diffangle/sameangle and contract from the input graph;
     * checks that the contract is sparse and, if it has 4 edges, has a triad. */
    private static void FindAngles(int[,] graph, int[,] angle, int[,] diffangle,
        int[,] sameangle, int[] contract)
    {
        int a, b, c, h, i, j, u, v, w, edges;
        var edgeno = CreateEdges();
        var neighbour = new int[Graph.VERTS];

        edges = 3 * graph[0, 0] - 3 - graph[0, 1];
        if (edges >= Graph.EDGES)
        {
            Console.WriteLine($"Configuration has more than {Graph.EDGES - 1} edges");
            Environment.Exit(20);
        }
        Strip(graph, edgeno);
        for (i = 0; i < Graph.EDGES + 1; i++)
            contract[i] = 0;
        contract[0] = graph[0, 4];
        if (contract[0] < 0 || contract[0] > 4)
        {
            Console.WriteLine("         ***  ERROR: INVALID CONTRACT  ***\n");
            Environment.Exit(27);
        }
        for (i = 5; i <= 2 * contract[0] + 4; i++)
            if (graph[0, i] < 1 || graph[0, i] > graph[0, 0])
            {
                Console.WriteLine("         ***  ERROR: ILLEGAL CONTRACT  ***\n");
                Environment.Exit(29);
            }
        contract[Graph.EDGES] = graph[0, 3];
        for (i = 1; i <= contract[0]; i++)
        {
            u = graph[0, (2 * i + 3)];
            v = graph[0, (2 * i + 4)];
            if (edgeno[u, v] < 1)
            {
                Console.WriteLine("         ***  ERROR: CONTRACT CONTAINS NON-EDGE  ***\n");
                Environment.Exit(29);
            }
            contract[edgeno[u, v]] = 1;
        }
        for (i = 1; i <= graph[0, 1]; i++)
            if (contract[i] != 0)
            {
                Console.WriteLine("         ***  ERROR: CONTRACT IS NOT SPARSE  ***\n");
                Environment.Exit(21);
            }
        for (i = 1; i <= edges; i++)
        {
            diffangle[i, 0] = 0;
            sameangle[i, 0] = 0;
            angle[i, 0] = 0;
        }
        diffangle[0, 0] = graph[0, 0];
        angle[0, 0] = graph[0, 0];
        diffangle[0, 1] = graph[0, 1];
        angle[0, 1] = graph[0, 1];
        diffangle[0, 2] = edges;
        angle[0, 2] = edges;

        for (v = 1; v <= graph[0, 0]; v++)
        {
            for (h = 1; h <= graph[v, 0]; h++)
            {
                if ((v <= graph[0, 1]) && (h == graph[v, 0]))
                    continue;
                i = (h < graph[v, 0]) ? h + 1 : 1;
                u = graph[v, h];
                w = graph[v, i];
                a = edgeno[v, w];
                b = edgeno[u, w];
                c = edgeno[u, v];
                if ((contract[a] != 0) && (contract[b] != 0))
                {
                    Console.WriteLine("         ***  ERROR: CONTRACT IS NOT SPARSE  ***\n");
                    Environment.Exit(22);
                }
                if (a > c)
                {
                    angle[c, (++angle[c, 0])] = a;
                    if ((contract[a] == 0) && (contract[b] == 0) && (contract[c] == 0))
                        diffangle[c, (++diffangle[c, 0])] = a;
                    if (contract[b] != 0)
                        sameangle[c, (++sameangle[c, 0])] = a;
                }
                if (b > c)
                {
                    angle[c, (++angle[c, 0])] = b;
                    if ((contract[a] == 0) && (contract[b] == 0) && (contract[c] == 0))
                        diffangle[c, (++diffangle[c, 0])] = b;
                    if (contract[a] != 0)
                        sameangle[c, (++sameangle[c, 0])] = b;
                }
            }
        }

        /* checking that there is a triad */
        if (contract[0] < 4)
            return;
        for (v = graph[0, 1] + 1; v <= graph[0, 0]; v++)
        {
            /* v is a candidate triad */
            a = 0;
            for (i = 1; i <= graph[v, 0]; i++)
            {
                u = graph[v, i];
                for (j = 5; j <= 12; j++)
                    if (u == graph[0, j])
                    {
                        a++;
                        break;
                    }
            }
            if (a < 3)
                continue;
            if (graph[v, 0] >= 6)
                return;
            for (u = 1; u <= graph[0, 0]; u++)
                neighbour[u] = 0;
            for (i = 1; i <= graph[v, 0]; i++)
                neighbour[graph[v, i]] = 1;
            for (j = 5; j <= 12; j++)
            {
                if (neighbour[graph[0, j]] == 0)
                    return;
            }
        }
        Console.WriteLine("         ***  ERROR: CONTRACT HAS NO TRIAD  ***\n");
        Environment.Exit(28);
    }

    /* computes C_0 and stores it in live. Returns the number of such codes. */
    private static int FindLive(byte[] live, int ncodes, int[,] angle, int[] power,
        int extentclaim)
    {
        int j, i, u, extent, bigno, edges, ring;
        var c = new int[Graph.EDGES];
        var forbidden = new int[Graph.EDGES];
        int[] am = new int[angle.GetLength(1)];

        ring = angle[0, 1];
        edges = angle[0, 2];
        bigno = (power[(ring + 1)] - 1) / 2;
        c[edges] = 1;
        j = edges - 1;
        c[j] = 2;
        forbidden[j] = 5;
        for (extent = 0; ;)
        {
            while ((forbidden[j] & c[j]) != 0)
            {
                c[j] <<= 1;
                while ((c[j] & 8) != 0)
                {
                    if (j >= edges - 1)
                    {
                        PrintStatus(ring, ncodes, extent, extentclaim);
                        return ncodes - extent;
                    }
                    j++;
                    c[j] <<= 1;
                }
            }
            if (j == ring + 1)
            {
                Record(c, power, ring, angle, live, ref extent, bigno);
                c[j] <<= 1;
                while ((c[j] & 8) != 0)
                {
                    if (j >= edges - 1)
                    {
                        PrintStatus(ring, ncodes, extent, extentclaim);
                        return ncodes - extent;
                    }
                    j++;
                    c[j] <<= 1;
                }
            }
            else
            {
                j--;
                for (int k = 0; k < am.Length; k++)
                    am[k] = angle[j, k];
                c[j] = 1;
                u = 0;
                for (i = 1; i <= am[0]; i++)
                    u |= c[am[i]];
                forbidden[j] = u;
            }
        }
    }

    /* checks that no colouring in live is the restriction to E(R) of a
     * tri-colouring of the free extension modulo the specified contract. */
    private static void CheckContract(byte[] live, int nlive, int[,] diffangle,
        int[,] sameangle, int[] contract, int[] power)
    {
        int j, i, u, ring, bigno, start;
        var c = new int[Graph.EDGES];
        var forbidden = new int[Graph.EDGES];
        var dm = new int[diffangle.GetLength(1)];
        var sm = new int[sameangle.GetLength(1)];

        if (nlive == 0)
        {
            if (contract[0] == 0)
            {
                Console.WriteLine();
                return;
            }
            else
            {
                Console.WriteLine("         ***  ERROR: CONTRACT PROPOSED  ***\n");
                Environment.Exit(23);
            }
        }
        if (contract[0] == 0)
        {
            Console.WriteLine("       ***  ERROR: NO CONTRACT PROPOSED  ***\n");
            Environment.Exit(24);
        }
        if (nlive != contract[Graph.EDGES])
        {
            Console.WriteLine("       ***  ERROR: DISCREPANCY IN EXTERIOR SIZE  ***\n");
            Environment.Exit(25);
        }
        ring = diffangle[0, 1];
        bigno = (power[(ring + 1)] - 1) / 2;
        start = diffangle[0, 2];
        while (contract[start] != 0)
            start--;
        c[start] = 1;
        j = start;
        j--;
        while (contract[j] != 0)
            j--;
        for (int k = 0; k < dm.Length; k++)
        {
            dm[k] = diffangle[j, k];
            sm[k] = sameangle[j, k];
        }
        c[j] = 1;
        u = 4;
        for (i = 1; i <= dm[0]; i++)
            u |= c[dm[i]];
        for (i = 1; i <= sm[0]; i++)
            u |= ~c[sm[i]];
        forbidden[j] = u;

        for (; ; )
        {
            while ((forbidden[j] & c[j]) != 0)
            {
                c[j] <<= 1;
                while ((c[j] & 8) != 0)
                {
                    j++;
                    while (contract[j] != 0)
                        j++;
                    if (j >= start)
                    {
                        Console.WriteLine("               ***  Contract confirmed  ***\n");
                        ContractCount++;
                        return;
                    }
                    c[j] <<= 1;
                }
            }
            if (j == 1)
            {
                if (InLive(c, power, ring, live, bigno) != 0)
                {
                    Console.WriteLine("       ***  ERROR: INPUT CONTRACT IS INCORRECT  ***\n");
                    Environment.Exit(26);
                }
                c[j] <<= 1;
                while ((c[j] & 8) != 0)
                {
                    j++;
                    while (contract[j] != 0)
                        j++;
                    if (j >= start)
                    {
                        Console.WriteLine("               ***  Contract confirmed  ***\n");
                        ContractCount++;
                        return;
                    }
                    c[j] <<= 1;
                }
                continue;
            }
            j--;
            while (contract[j] != 0)
                j--;
            for (int k = 0; k < dm.Length; k++)
            {
                dm[k] = diffangle[j, k];
                sm[k] = sameangle[j, k];
            }
            c[j] = 1;
            u = 0;
            for (i = 1; i <= dm[0]; i++)
                u |= c[dm[i]];
            for (i = 1; i <= sm[0]; i++)
                u |= ~c[sm[i]];
            forbidden[j] = u;
        }
    }

    private static void PrintStatus(int ring, int totalcols, int extent, int extentclaim)
    {
        Console.WriteLine($"\n\n   This has ring-size {ring}, so there are {totalcols} colourings total,");
        Console.WriteLine($"   and {SiMatchNumbers[ring]} balanced signed matchings.");
        Console.Write($"\n   There are {extent} colourings that extend to the configuration.");
        if (extent != extentclaim)
        {
            Console.WriteLine("\n   *** ERROR: DISCREPANCY IN NUMBER OF EXTENDING COLOURINGS ***");
            Environment.Exit(31);
        }
        Console.WriteLine("\n\n            remaining               remaining balanced");
        Console.WriteLine("           colourings               signed matchings");
        Console.Write("\n              {0,7}", totalcols - extent);
        Console.Out.Flush();
    }

    /* Given a colouring specified by a 1,2,4-valued function "col", it computes
     * the corresponding number, checks if it is in live, and if so removes it. */
    private static void Record(int[] col, int[] power, int ring, int[,] angle,
        byte[] live, ref int p, int bigno)
    {
        var weight = new int[5];
        int colno, sum, i, min, max, w;

        for (i = 1; i < 5; i++)
            weight[i] = 0;
        for (i = 1; i <= ring; i++)
        {
            sum = 7 - col[angle[i, 1]] - col[angle[i, 2]];
            weight[sum] += power[i];
        }
        min = weight[4];
        max = weight[4];
        for (i = 1; i <= 2; i++)
        {
            w = weight[i];
            if (w < min)
                min = w;
            else if (w > max)
                max = w;
        }
        colno = bigno - 2 * min - max;
        if (live[colno] != 0)
        {
            p++;
            live[colno] = 0;
        }
    }

    /* Same as "record", but returns whether the colouring is in live and does
     * not change live. */
    private static int InLive(int[] col, int[] power, int ring, byte[] live, int bigno)
    {
        var weight = new int[5];
        int colno, i, min, max, w;

        for (i = 1; i < 5; i++)
            weight[i] = 0;
        for (i = 1; i <= ring; i++)
            weight[col[i]] += power[i];
        min = weight[4];
        max = weight[4];
        for (i = 1; i <= 2; i++)
        {
            w = weight[i];
            if (w < min)
                min = w;
            else if (w > max)
                max = w;
        }
        colno = bigno - 2 * min - max;
        return live[colno];
    }

    /* Splits a line into the integers it starts with (mimics consecutive
     * sscanf "%ld" reads: stops at the first token that is not an integer). */
    private static int[] Split(string s)
    {
        var values = new int[16];
        int n = 0;
        if (s != null)
        {
            var parts = s.Split([' ', '\t'], StringSplitOptions.RemoveEmptyEntries);
            foreach (var p in parts)
            {
                if (!int.TryParse(p, out var v))
                    break;
                if (n < values.Length)
                    values[n] = v;
                n++;
            }
        }
        var cnt = n < values.Length ? n : values.Length;
        var res = new int[cnt];
        Array.Copy(values, res, cnt);
        return res;
    }

    /* Reads one graph from file F and stores in A. Returns 0 on success,
     * 1 on end of file, exits on error. */
    private static int ReadGraph(int[,] A, StreamReader reader, StringBuilder? builder = null)
    {
        //name,
        //d,d,d,d A(0:0-3)
        //contact A(0:4-9)
        //adjlist
        //coordinate
        string name, line;
        int d, i, j, k, n, r;
        int[] tv;

        /* skip leading blank lines, then read the configuration name */
        while (true)
        {
            if ((line = reader.ReadLine()) == null)
                return 1;
            int t = 0;
            while (t < line.Length && (line[t] == ' ' || line[t] == '\t'))
                t++;
            if (t >= line.Length)
                continue;
            name = line;
            break;
        }
        builder?.Append(name);

        line = reader.ReadLine();
        tv = Split(line);
        if (tv.Length < 4)
        {
            Console.WriteLine($"Error on line 2 while reading {name}");
            Environment.Exit(11);
        }
        A[0, 0] = tv[0];
        A[0, 1] = tv[1];
        A[0, 2] = tv[2];
        A[0, 3] = tv[3];
        n = A[0, 0];
        r = A[0, 1];
        if (n >= Graph.VERTS)
        {
            Console.WriteLine($" {name} has more than {Graph.VERTS - 1} vertices");
            Environment.Exit(17);
        }

        /* Contract line */
        line = reader.ReadLine();
        tv = Split(line);
        for (i = 0; i < 9; i++)
            A[0, (4 + i)] = (i < tv.Length) ? tv[i] : 0;
        i = 9 < tv.Length ? 9 : tv.Length;
        if (2 * A[0, 4] + 1 != i)
        {
            Console.WriteLine($"Error on line 3 while reading {name}");
            Environment.Exit(13);
        }

        /* adjacency lists */
        for (i = 1; i <= n; i++)
        {
            line = reader.ReadLine();
            tv = Split(line);
            if (tv.Length < 2 || i != tv[0])
            {
                Console.WriteLine($"Error while reading vertex {i} of {name}");
                Environment.Exit(14);
            }
            A[i, 0] = tv[1];
            if (A[i, 0] >= Graph.DEG)
            {
                Console.WriteLine($"Vertex degree larger than {Graph.DEG - 1} in {name}");
                Environment.Exit(14);
            }
            for (j = 1; j <= A[i, 0]; j++)
            {
                if (j + 2 > tv.Length)
                {
                    Console.WriteLine($"Error while reading neighbour {j} of {i} of {name}");
                    Environment.Exit(15);
                }
                A[i, j] = tv[(2 + j - 1)];
            }
        }

        /* coordinates */
        for (i = 1; i <= n;)
        {
            line = reader.ReadLine();
            tv = Split(line);
            k = (tv.Length < 8) ? tv.Length : 8;
            if (k == 0)
            {
                Console.WriteLine($"Error while reading coordinates of {name}");
                Environment.Exit(17);
            }
            i += k;
        }

        /* a blank line must follow */
        line = reader.ReadLine();
        if (line != null)
        {
            int t = 0;
            while (t < line.Length && (line[t] == ' ' || line[t] == '\t'))
                t++;
            if (t < line.Length)
            {
                Console.WriteLine($"No blank line following configuration {name}");
                Environment.Exit(18);
            }
        }

        /* verifying condition (1) */
        if (r < 2 || n <= r)
            ReportReadError(1, name);
        /* condition (2) */
        for (i = 1; i <= r; i++)
            if (A[i, 0] < 3 || A[i, 0] >= n)
                ReportReadError(2, name);
        for (i = r + 1; i <= n; i++)
            if (A[i, 0] < 5 || A[i, 0] >= n)
                ReportReadError(2, name);
        /* condition (3) */
        for (i = 1; i <= n; i++)
            for (j = 1; j <= A[i, 0]; j++)
                if (A[i, j] < 1 || A[i, j] > n)
                    ReportReadError(3, name);
        /* condition (4) */
        for (i = 1; i <= r; i++)
        {
            if (A[i, 1] != (i == r ? 1 : i + 1))
                ReportReadError(4, name);
            if (A[i, A[i, 0]] != (i == 1 ? r : i - 1))
                ReportReadError(4, name);
            for (j = 2; j < A[i, 0]; j++)
                if (A[i, j] <= r || A[i, j] > n)
                    ReportReadError(4, name);
        }
        /* condition (5) */
        k = 0;
        for (i = 1; i <= n; i++)
            k += A[i, 0];
        if (k != 6 * (n - 1) - 2 * r)
            ReportReadError(5, name);
        /* condition (6) */
        for (i = r + 1; i <= n; i++)
        {
            k = 0;
            d = A[i, 0];
            for (j = 1; j <= d; j++)
                if (A[i, j] > r && A[i, (j < d ? j + 1 : 1)] <= r)
                {
                    k++;
                    if (A[i, (j < d - 1 ? j + 2 : j + 2 - d)] <= r)
                        k++;
                }
            if (k > 2)
                ReportReadError(6, name);
        }
        /* condition (7) */
        for (i = 1; i <= n; i++)
            for (j = 1; j <= A[i, 0]; j++)
            {
                int a;
                if (j == A[i, 0])
                {
                    if (i <= r)
                        continue;
                    a = A[i, 1];
                }
                else
                    a = A[i, (j + 1)];
                k = A[i, j];
                int p;
                for (p = 1; p < A[k, 0]; p++)
                    if (a == A[k, p] && i == A[k, (p + 1)])
                        break;
                if (p == A[k, 0] && (a != A[k, p] || i != A[k, 1]))
                    ReportReadError(7, name);
            }

        return 0;
    }

    private static void ReportReadError(int n, string name)
    {
        Console.WriteLine($"Error {n} while reading configuration {name}");
        Environment.Exit(57);
    }

    /* Reads one graph from file F and stores in A. Returns 0 on success,
  * 1 on end of file, exits on error. */
    private static Graph? ReadGraph(StreamReader reader)
    {
        var g = new Graph();
        //name,
        //d,d,d,d A(0:0-3)
        //contact A(0:4-9)
        //adjlist
        //coordinate
        string name, line;
        int i, j, k, n, r;
        int[] tv;

        /* skip leading blank lines, then read the configuration name */
        while (true)
        {
            if ((line = reader.ReadLine()) == null)
                return null;
            int t = 0;
            while (t < line.Length && (line[t] == ' ' || line[t] == '\t'))
                t++;
            if (t >= line.Length)
                continue;
            name = line;
            break;
        }
        g.Name = name;

        line = reader.ReadLine();
        tv = Split(line);
        if (tv.Length < 4)
            return null;

        n = g.Parameters[0] = tv[0];
        r = g.Parameters[1] = tv[1];
        g.Parameters[2] = tv[2];
        g.Parameters[3] = tv[3];
        if (n >= Graph.VERTS)
            return null;

        /* Contract line */
        line = reader.ReadLine();
        tv = Split(line);
        for (i = 0; i < 9; i++)
            g.Contract[i] = (i < tv.Length) ? tv[i] : 0;
        i = 9 < tv.Length ? 9 : tv.Length;
        if (2 * g.Contract[0] + 1 != i)
            return null;

        g.Adjacency = new int[Graph.VERTS, Graph.DEG];

        /* adjacency lists */
        for (i = 1; i <= n; i++)
        {
            line = reader.ReadLine();
            tv = Split(line);
            //tv[0]:index
            //tv[1]:count
            if (tv.Length < 2 || i != tv[0])
                return null;

            var cnt = tv[1];
            if (cnt >= Graph.DEG) return null;
            for (j = 1; j <= cnt; j++)
            {
                if (j + 2 > tv.Length)
                    return null;
                g.Adjacency[i - 1, j - 1] = tv[(2 + j - 1)];
            }
        }

        /* coordinates */
        for (i = 1; i <= n;)
        {
            line = reader.ReadLine();
            tv = Split(line);
            g.Coordinates.Add(tv);
            k = (tv.Length < 8) ? tv.Length : 8;
            if (k == 0)
                return null;
            i += k;
        }

        /* a blank line must follow */
        line = reader.ReadLine();
        if (line != null)
        {
            int t = 0;
            while (t < line.Length && (line[t] == ' ' || line[t] == '\t'))
                t++;
            if (t < line.Length)
                return null;
        }
        return g;
    }
}