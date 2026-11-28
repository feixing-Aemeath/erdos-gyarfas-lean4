# 第六轮审计报告：路径宽、树宽 4 子类与新见证

- 审计日期：2026-11-28。
- 固定审计提交：[`4308bb6171aaaf7b5303689273907ef9ce0f301b`](https://github.com/feixing-Aemeath/erdos-gyarfas-lean4/tree/4308bb6171aaaf7b5303689273907ef9ce0f301b)。
- 上轮基线：[`2bf20e531e3d4551026ddd8cdda441042cfd6db3`](https://github.com/feixing-Aemeath/erdos-gyarfas-lean4/tree/2bf20e531e3d4551026ddd8cdda441042cfd6db3)。
- 审计执行：ChatGPT，包含源码语义审阅、实际构建、完整类型与公理依赖检查、独立图计算。
- 相关文档：[审计索引](../AUDIT.md) · [第五轮报告](round5-audit-2026-11-28.md)。

## 1. 结论

**两个新增证明模块实际编译通过；在重点审阅的定义、归纳覆盖、检查器和最终定理连接中，未发现确定的核心正确性漏洞。** 路宽 ≤ 4、无三角形且树宽 ≤ 4 的正式证明已有实测支持。

**“全部树宽 ≤ 4 都已计算证毕”仍不能列为本次已复核成果。** 当前 Lean 源码没有给出该一般图类的二幂圈全称定理，报告所引用的外部程序和证书也未随此提交交付。文档问题与缺失证据不应被误述为已发现核心 Lean 证明错误。

本报告记录已完成的第六轮审计。没有逐条人工重算全部数值证书，没有执行 `leanchecker --fresh`，也没有重新完成全领域数学新颖性检索。

## 2. 实际构建、类型与公理核验

使用官方 Lean 4.36.0，编译器提交为 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。发布包 SHA-256 经核对为：

```text
2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb
```

旧八个模块、工具链声明及 Lake 配置与上轮完全一致，因此复用上轮已实际验证的编译缓存；八个旧 `.olean` 的时间戳均未改变。本次实际重建两个新增模块和更新后的聚合入口。

| 项目 | 实测结果 |
|---|---|
| `Round6Proof.lean` | 通过，303 秒 |
| `Round6Search.lean` | 通过，384 秒 |
| 原样增量 `verify.sh` | 退出码 0，总耗时 690.189 秒，约 11 分 30 秒 |
| 构建错误与警告 | 均为 0 |
| 最大子进程 RSS | 1,290,672 KiB，约 1.231 GiB |
| `Audit.lean` 的重点声明 | 61/61 匹配，其中新增 18 项；无缺失、异常公理或未解析输出 |
| 61 项完整类型检查 | 退出码 0；未发现额外的生成性、状态可达性或特殊证书前提 |
| 全部新模块声明依赖检查 | 退出码 0，约 7.03 秒 |

额外审计按 Lean 环境记录的真实来源模块枚举，并调用官方 `Lean.collectAxioms`：

| 模块 | 声明数 | 异常公理 |
|---|---:|---:|
| `Round6Proof` | 7,766 | 0 |
| `Round6Search` | 2,392 | 0 |
| 合计 | 10,158 | 0 |

这里包括私有引理和自动生成声明，不能称为 10,158 个新数学定理。所有实际依赖均包含于 `propext`、`Classical.choice`、`Quot.sound`；没有发现 `sorryAx`、`_native` 或自定义数学公理。静态检查也未发现 `sorry`、`admit`、`native_decide`、`unsafe`、跳过内核检查的选项或项目外第三方导入。

详见[实测汇总](evidence/round6-summary.json)和[61 项逐项结果](evidence/round6-headline-axioms.json)。本次判断没有依赖 `verify.sh` 最后的成功提示，脚本问题见 R6-04。

## 3. 新增数学结果及语义范围

下表以非空有限简单图且最小度至少 3 为背景。

| 条件 | 结论 | 核验状态 |
|---|---|---|
| 路宽 ≤ 3 | 含四圈或八圈 | 形式化构建与重点语义检查通过 |
| 路宽 ≤ 3 且无四圈 | 至少 10 个顶点，并存在 10 点例子 | 全称最小性与见证均通过 |
| 路宽 ≤ 4 | 含四圈、八圈或十六圈 | 形式化构建与重点语义检查通过 |
| 无三角形且树宽 ≤ 4 | 含四圈或八圈 | 形式化构建与重点语义检查通过 |
| 树宽 ≤ 4 | 围长至多 5，Petersen 图取等 | 形式化构建与重点语义检查通过 |
| 删去三度顶点后，剥离前沿宽度 ≤ 4 | 原图含四圈或八圈 | 形式化构建与重点语义检查通过 |
| 一般树宽 ≤ 4 | 含四圈、八圈、十六圈或三十二圈 | 报告称外部计算已解决，本次未复核 |

### 3.1 路宽主证明

[`PathDecomposition`](https://github.com/feixing-Aemeath/erdos-gyarfas-lean4/blob/4308bb6171aaaf7b5303689273907ef9ce0f301b/ErdosGyarfas/Round6Proof.lean#L17) 使用标准条件：袋大小 ≤ `w+1`、袋内不重复、全部顶点与边覆盖、每个顶点出现位置满足区间性。它不要求输入图本身已经是区间图或弦图。

`PathDecomposition.linearRun` 从任意标准路径分解构造线性前沿；`LinearRun` 明确包含新点立即遗忘的 `dropNew` 分支。`PathArgument.mapped` 对任意长度前沿过程做归纳，因此没有有限顶点数上限。状态保存完整图模型，`FreeIso` 和 `Chart` 正式传递前沿集合、顶点单射、原图邻接与已处理边的覆盖。`chartCycle` 将合法模型圈提升为原图简单圈，包括闭合边。

源码定位：[分解转换](https://github.com/feixing-Aemeath/erdos-gyarfas-lean4/blob/4308bb6171aaaf7b5303689273907ef9ce0f301b/ErdosGyarfas/Round6Proof.lean#L215)、[任意前沿归纳](https://github.com/feixing-Aemeath/erdos-gyarfas-lean4/blob/4308bb6171aaaf7b5303689273907ef9ce0f301b/ErdosGyarfas/Round6Proof.lean#L4470)、[最终路径宽定理](https://github.com/feixing-Aemeath/erdos-gyarfas-lean4/blob/4308bb6171aaaf7b5303689273907ef9ce0f301b/ErdosGyarfas/Round6Proof.lean#L14931)。

10 点最小性有真正的全称定理：先由路宽 3 主定理及无四圈条件得到八圈，再通过 `ten_le_order_of_square_free_octagon` 排除 8、9 阶。这不依赖外部 BFS 的声称。[最小阶引理](https://github.com/feixing-Aemeath/erdos-gyarfas-lean4/blob/4308bb6171aaaf7b5303689273907ef9ce0f301b/ErdosGyarfas/Round6Proof.lean#L1250) · [最终最小性定理](https://github.com/feixing-Aemeath/erdos-gyarfas-lean4/blob/4308bb6171aaaf7b5303689273907ef9ce0f301b/ErdosGyarfas/Round6Proof.lean#L14977)。

### 3.2 剥离与树宽 4 子类

剥离前沿指全部尚未删除、且在当前剩余图中度数 ≤ 2 的顶点。合法序列每步选择其中一顶点，限制整个前沿大小，并最终删光。这个自定义参数应在论文中明确给出，不能与标准路宽互换。

`Frame` 精确表示整个剩余图；`chooseNeighbors` 覆盖恢复顶点时的 0／1／2 个旧邻点选择；候选表之外的情况通过正式证明违反前沿上界而排除。`enumerate` 对任意完整删除序列归纳。最终删点定理只要求指定顶点为三度，其余顶点可以有更高度数。[最终剥离定理](https://github.com/feixing-Aemeath/erdos-gyarfas-lean4/blob/4308bb6171aaaf7b5303689273907ef9ce0f301b/ErdosGyarfas/Round6Search.lean#L3923)。

树宽 4 部分的实际全称结论分别为“三圈或四圈或五圈”和“三圈或四圈或八圈”。第二条需要无三角形假设才推出二幂圈结论。局部分类、袋容量矛盾、顶点互异及原图简单圈的连接均实际存在。[围长定理](https://github.com/feixing-Aemeath/erdos-gyarfas-lean4/blob/4308bb6171aaaf7b5303689273907ef9ce0f301b/ErdosGyarfas/Round6Search.lean#L4165) · [无三角形定理](https://github.com/feixing-Aemeath/erdos-gyarfas-lean4/blob/4308bb6171aaaf7b5303689273907ef9ce0f301b/ErdosGyarfas/Round6Search.lean#L6971)。

## 4. 三个具体图的独立复算

以下结果由独立 Python 实现从实际 Lean 邻接数据读取后计算。圈数量是外部复算结果，不应据此声称源码已经形式化了这些精确计数。

| 图 | 独立结果 |
|---|---|
| 10 点 | 15 条边，所有度数为 3；无四圈，恰有 9 个八圈；7 个袋、最大袋大小 4 的路径分解有效 |
| 33 点 | 50 条边，32 个三度点、1 个四度点；无四圈和八圈，恰有 429 个十六圈；30 个袋、最大袋大小 5 的路径分解有效；五个连通、不交、两两相接的分支集给出 K5 minor，树宽和路宽均恰为 4 |
| 106 点 | 159 条边，全部三度；无四圈、八圈、十六圈，显式三十二圈有效；删除顶点 0 的宽度 3 证书有效，整图树宽恰为 4，删点图树宽恰为 3 |

106 点图还独立找到了 10 个连通不交分支集合组成的最小度 4 minor，并核查了全部相接关系，为树宽下界提供另一种证据。其具体分支集合保存在[图核对结果](evidence/round6-graph-checks.json)中。

Lean 最终声明：[10 点见证](https://github.com/feixing-Aemeath/erdos-gyarfas-lean4/blob/4308bb6171aaaf7b5303689273907ef9ce0f301b/ErdosGyarfas/Round6Proof.lean#L1463)、[33 点见证](https://github.com/feixing-Aemeath/erdos-gyarfas-lean4/blob/4308bb6171aaaf7b5303689273907ef9ce0f301b/ErdosGyarfas/Round6Proof.lean#L14958)、[106 点见证](https://github.com/feixing-Aemeath/erdos-gyarfas-lean4/blob/4308bb6171aaaf7b5303689273907ef9ce0f301b/ErdosGyarfas/Round6Proof.lean#L4012)。

33 点见证足以证明路宽 4 的长度界 16 是紧的。106 点见证证明一般树宽 4 中确实允许首个二幂圈长为 32；单个见证不能证明 32 是整个图类的统一上界。

## 5. 确认的问题与建议

### R6-01：一般树宽 4 的外部计算证明缺材料，报告状态冲突

README 和反例报告声称两套程序在 2,334 个边界状态上闭合，并解决一般树宽 4 及相应最小阶。但引用的 `workers/counterexample/r6_four_results/README.md`、`center.log`、`minimum.json` 等均不在该提交内。反例报告的 117 个本地链接中，110 个失效，涉及 108 个不同目标文件。

同时，结构报告仍写删点类最小阶开放、区间为 28–105，且统一四种目标圈长的结论仍开放；反例报告则写已计算解决，最小阶为 105／106。这可能是任务线报告未同步，应说明哪些旧状态已被后续证据替代。[结构报告第 129 行](https://github.com/feixing-Aemeath/erdos-gyarfas-lean4/blob/4308bb6171aaaf7b5303689273907ef9ce0f301b/reports/report_structural.md#L129) · [反例报告第 210 行起](https://github.com/feixing-Aemeath/erdos-gyarfas-lean4/blob/4308bb6171aaaf7b5303689273907ef9ce0f301b/reports/report_counterexample.md#L210)。

建议补交完整实现、状态语义、所有构造操作的覆盖与闭合论证、剪枝和同构处理的正确性说明、证书与复现命令。在补齐前，将这项列为本次未复现的外部计算结果。

### R6-02：见证存在性与最小顶点数的标注混在一起

当前证据等级为：

- 10：见证与全称最小性定理均已形式化。
- 33：见证及长度紧性已形式化；32 阶以内排除仍是外部计算。
- 34：上轮见证已形式化；最小性仍是外部计算。
- 105／106：最小阶结论仍是外部计算；本轮正式核验的是 106 点见证。

`pathwidth_four_sharp` 只有一个 33 点见证的存在性类型，没有对所有小于 33 阶图的排除。结构报告对此区分准确，README 汇总表的“verified in Lean 4; exact minimum”容易扩大形式化范围。[README 表格](https://github.com/feixing-Aemeath/erdos-gyarfas-lean4/blob/4308bb6171aaaf7b5303689273907ef9ce0f301b/README.md#L19) · [结构报告的正确区分](https://github.com/feixing-Aemeath/erdos-gyarfas-lean4/blob/4308bb6171aaaf7b5303689273907ef9ce0f301b/reports/report_structural.md#L117)。

建议将表格拆成“紧性见证”和“最小阶及证据”。这些最小性缺口不影响已经成立的圈长紧性。

### R6-03：minor 引理与检查计数的措辞应更精确

README 将 `MinorBound.width_of_minor` 描述为一般树宽 minor 单调性。实际定理证明：若存在最小度至少 d 的 minor 模型，则任何宽 w 消去序满足 d ≤ w。它足以通过 K5 minor 得到树宽至少 4，但没有完整形式化任意 minor H 的树宽不大于 G 的树宽。[实际类型](https://github.com/feixing-Aemeath/erdos-gyarfas-lean4/blob/4308bb6171aaaf7b5303689273907ef9ce0f301b/ErdosGyarfas/Round6Proof.lean#L3059)。

建议称为“基于 minor 分支集合的树宽下界引理”。另外，53,600 是路宽 3 和路宽 4 检查的合计：前者 320 项，后者 53,280 项。README 的计数应明确这个范围。这两处不影响对应证明的正确性。

### R6-04：公理白名单门禁仍未修复

`verify.sh` 相对上一轮只增加了两个构建目标。现第 32 行仍仅按审计行首前缀过滤整行，第 33 行对异常只给警告，第 36 行仍报告成功。[脚本位置](https://github.com/feixing-Aemeath/erdos-gyarfas-lean4/blob/4308bb6171aaaf7b5303689273907ef9ce0f301b/verify.sh#L32)。

上一轮用模拟输出 `'fake' depends on axioms: [FalseIsTrue]` 已复现错误成功；本轮通过差异核对确认逻辑原样保留。本次已另行严格解析 61 项真实输出，并检查全部新模块声明，均通过。

建议逐项解析完整依赖集合并核对目标名单，遇到未知公理、缺少目标或无法解析输出时非零退出。这是验证基础设施问题，不是当前证明出现异常公理的证据。

## 6. 复核附件与运行方式

在仓库根目录、使用固定 Lean 工具链运行：

```sh
lake build ErdosGyarfas.Round6Proof
lake build ErdosGyarfas.Round6Search
lake build ErdosGyarfas
lake env lean -M 4096 -j 2 Audit.lean
lake env lean -M 4096 -j 2 reviews/verification/AllRound6Axioms.lean
python3 reviews/verification/check_round6_graphs.py
```

注意：`Audit.lean` 打印依赖；其输出仍须实际核对。随附的 `AllRound6Axioms.lean` 会按来源模块核查全部 Round 6 声明，对异常依赖直接报错。图脚本使用 Python 标准库，默认从脚本位置定位仓库；支持 `--repo-root` 指定仓库、`--output` 保存结果。

附件：[构建汇总](evidence/round6-summary.json)、[61 项依赖结果](evidence/round6-headline-axioms.json)、[图结果](evidence/round6-graph-checks.json)、[全声明公理检查器](verification/AllRound6Axioms.lean)、[独立图脚本](verification/check_round6_graphs.py)。原有完整控制台日志未在此重复归档。

## 7. 对成果组织的评价

这一轮可靠的增量包括路径宽 4 全类、无三角形树宽 4 全类、10 点精确最小性和新的树宽 4 见证。它们为本科论文增加了清楚的定理主线与边界例。论文正文应解释标准分解到状态归纳的连接、为何所有操作均被覆盖，以及为何模型中的圈必然是原图简单圈。

发表判断还需系统查新、可读的数学证明和完整外部计算材料。下一步最有价值的交付是补齐一般树宽 4 的计算证明，再对那项最强声明开展独立审计。
