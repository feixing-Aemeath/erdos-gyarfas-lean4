# 第五轮审计报告：树宽 ≤ 3 的 Erdős–Gyárfás 结果

- **审计日期：**2026-11-28。
- **审计对象：**[`2bf20e531e3d4551026ddd8cdda441042cfd6db3`](https://github.com/feixing-Aemeath/erdos-gyarfas-lean4/tree/2bf20e531e3d4551026ddd8cdda441042cfd6db3)。
- **执行方式：**ChatGPT 的源码语义审阅、官方 Lean 工具链实测及独立图计算。
- **版本范围：**本报告记录第五轮提交的审计快照；后续提交另见[第六轮续审](round6-audit-2026-11-28.md)。下文源码链接均固定到第五轮提交。

## 结论

**树宽 ≤ 3 主定理、长度上界 16 的紧性见证，以及树宽 ≤ 2 的删立方点定理，均通过了本次源码重建。在重点审阅的定义、证书检查器和任意规模覆盖连接中，没有发现确定的正确性漏洞。**

主要问题集中在交付与表述：34 顶点最小性等外部计算缺少附件，README 混写了 10,650 顶点图的形式化范围，验证脚本的公理白名单门禁没有真正检查完整公理集合。这些问题不推翻本次已核验的核心定理。

## 1. 实际构建与依赖核验

从空构建缓存开始，使用官方 Lean 4.36.0 运行原有验证流程。工具链发布包 SHA-256 与官方发布信息一致，编译器提交为 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。

| 项目 | 实测结果 |
|---|---|
| 8 个源码模块及聚合入口 | 全部通过，退出码 `0` |
| 总耗时 | 992.092 秒，约 16 分 32 秒 |
| `Round5Proof.lean` | 编译通过，582 秒 |
| 最大子进程 RSS | 2,743,040 KiB，约 2.616 GiB |
| 构建错误与警告 | 未发现 |
| 重点声明公理核对 | 43/43 匹配，无缺失、无异常依赖、无未解析输出 |
| 43 项声明的完整类型检查 | 通过 |

公理集合均包含于 `propext`、`Classical.choice`、`Quot.sound`，没有发现 `sorryAx`、`_native` 或自定义数学公理。源码扫描亦未发现 `sorry`、`admit`、`native_decide`、`unsafe`、跳过内核检查的选项或第三方库导入。

由于第 4 节所述脚本缺陷，审计另行严格解析了实际输出，逐项核对目标声明和完整公理集合，没有以脚本的成功提示代替检查。[重点审计清单](https://github.com/feixing-Aemeath/erdos-gyarfas-lean4/blob/2bf20e531e3d4551026ddd8cdda441042cfd6db3/Audit.lean)

本次完成的是干净源码构建、公理和类型核对；**没有另行执行 `leanchecker --fresh` 重放**。

## 2. 核心定理的语义核查

### 2.1 主定理范围正确

实际命题为：对非空有限简单图 $G$，

$$
\delta(G)\ge3,\quad \operatorname{tw}(G)\le3
\quad\Longrightarrow\quad
G\text{ 含 }C_4、C_8\text{ 或 }C_{16}.
$$

最终类型不限于立方图，不要求连通，也没有额外的状态可达性或特殊图生成性前提。[主定理](https://github.com/feixing-Aemeath/erdos-gyarfas-lean4/blob/2bf20e531e3d4551026ddd8cdda441042cfd6db3/ErdosGyarfas/Round5Proof.lean#L10766)

`SimpleGraphFin` 要求邻接对称、无自环；`degree` 统计不同邻点；`HasCycleOfLen` 要求顶点映射单射并检查闭合边，得到的是原图中的简单圈。`EliminationOrder` 明确存在覆盖原边的补全图，后邻点成团且数量受限，符合标准树宽的弦图补全刻画。[图与圈的定义](https://github.com/feixing-Aemeath/erdos-gyarfas-lean4/blob/2bf20e531e3d4551026ddd8cdda441042cfd6db3/ErdosGyarfas/Problem.lean#L4) · [宽度定义](https://github.com/feixing-Aemeath/erdos-gyarfas-lean4/blob/2bf20e531e3d4551026ddd8cdda441042cfd6db3/ErdosGyarfas/Round5Proof.lean#L20)

### 2.2 任意规模覆盖与简单圈连接实际存在

`clique_tree_of_order` 从任意符合宽度条件的图构造分解，`mapped` 对任意分解结构归纳，`with_rules` 完成根部处理。因此“八轮生成闭包”没有成为图阶数或分解深度的限制。[分解构造](https://github.com/feixing-Aemeath/erdos-gyarfas-lean4/blob/2bf20e531e3d4551026ddd8cdda441042cfd6db3/ErdosGyarfas/Round5Proof.lean#L319) · [归纳连接](https://github.com/feixing-Aemeath/erdos-gyarfas-lean4/blob/2bf20e531e3d4551026ddd8cdda441042cfd6db3/ErdosGyarfas/Round5Proof.lean#L4083)

62 个主状态保存小型完整图模型；转换检查完整同构或合法圈。`Chart` 保留到原图的单射与边对应关系，合并证明内部顶点不交，最终将模型圈提升成原图简单圈。检查器与分片覆盖接口已经审阅；31,248 条数值分支没有逐项人工重算，其接受性由实际内核构建核验。[模型与嵌入](https://github.com/feixing-Aemeath/erdos-gyarfas-lean4/blob/2bf20e531e3d4551026ddd8cdda441042cfd6db3/ErdosGyarfas/Round5Proof.lean#L3604)

### 2.3 删立方点定理已补齐标准分解接口

实际条件为 $\delta(G)\ge3$、$d_G(v)=3$、$\operatorname{tw}(G-v)\le2$，结论为原图含 $C_4$ 或 $C_8$。这里 $G-v$ 是标准删点诱导图，只要求指定顶点为三度。由任意宽度 2 消去序到两端分解、276 状态归纳及接回根顶点的连接均已写出，不需要调用者另供串并联分解证书。[最终定理](https://github.com/feixing-Aemeath/erdos-gyarfas-lean4/blob/2bf20e531e3d4551026ddd8cdda441042cfd6db3/ErdosGyarfas/Round5Proof.lean#L3549)

## 3. 具体图的独立计算

### 3.1 34 顶点紧性见证

从源码邻接表重建后的独立检查结果如下：

| 性质 | 结果 |
|---|---|
| 顶点、边、度数 | 34 点、51 边，全部三度 |
| 树宽 | 所给补全证书给出上界 3；最小度给出下界 3，故恰为 3 |
| 四圈与八圈 | 均为 0 |
| 十六圈 | 恰有 195 个；源码显式圈有效 |
| 全部单点删除 | 34 种删点图均仍有树宽至少 3 的见证 |

删点图的独立下界通过低度点删除和压缩获得：每次保留一个非空、最小度至少 3 的 minor。Lean 的见证与删点声明也构建通过。[相关声明](https://github.com/feixing-Aemeath/erdos-gyarfas-lean4/blob/2bf20e531e3d4551026ddd8cdda441042cfd6db3/ErdosGyarfas/Round5Proof.lean#L11308)

**这个例子足以证明长度上界 16 是紧的；无需先证明 34 是最小顶点数。**

### 3.2 10,650 顶点图

源码中的形式化结果覆盖立方性及显式 $C_{128}$。本次另行从周期邻接数据重建全图，独立确认连通、全部三度、无 $C_4,C_8,C_{16},C_{32},C_{64}$，以及显式 128 圈有效。[实际 Lean 定理](https://github.com/feixing-Aemeath/erdos-gyarfas-lean4/blob/2bf20e531e3d4551026ddd8cdda441042cfd6db3/ErdosGyarfas/Counterexample.lean#L689)

外部检查枚举了块内圈，并对全部 1,065 条跨块边删除后执行最短路检查；两端最短距离均为 65，故跨块圈至少长 66。报告声称的完整圈长谱 $\{3,5,6,7\}\cup[9,15]\cup[66,10650]$ 的全区间存在性，**本次未核验**。

## 4. 确定发现与修复建议

### R5-01：外部最小性和计算证据未完整交付

报告宣称排除了 33 阶以内的 13,988 个合规根补全，但所引 `workers/counterexample/r5_transfer_results/minimum_literal.tsv` 等文件及整个 `workers/` 目录均不在该提交中。该反例报告的 99 个本地链接中，93 个失效，涉及 92 个不同目标。[最小性声明与附件链接](https://github.com/feixing-Aemeath/erdos-gyarfas-lean4/blob/2bf20e531e3d4551026ddd8cdda441042cfd6db3/reports/report_counterexample.md#L188)

当前可确认 34 点见证与 16 的紧性，不能把“34 为目标图类最小阶”列为本次已复现结论。应补交实现、候选类定义、穷尽性与剪枝论证、同构处理及运行证据。缺少生成器不影响已内嵌 Lean 证书，但会影响仅在报告中存在的外部结论。

### R5-02：README 扩大了 10,650 点图的形式化覆盖范围

README 第 50、107 行将短圈排除列入形式化结果，但当前 Lean 声明只有立方性及显式 128 圈。报告第 72 行对此区分更准确。[README 英文](https://github.com/feixing-Aemeath/erdos-gyarfas-lean4/blob/2bf20e531e3d4551026ddd8cdda441042cfd6db3/README.md#L50) · [README 中文](https://github.com/feixing-Aemeath/erdos-gyarfas-lean4/blob/2bf20e531e3d4551026ddd8cdda441042cfd6db3/README.md#L107) · [报告说明](https://github.com/feixing-Aemeath/erdos-gyarfas-lean4/blob/2bf20e531e3d4551026ddd8cdda441042cfd6db3/reports/report_counterexample.md#L72)

应逐项注明：立方性与 $C_{128}$ 已形式化；连通性和五种排除属于外部计算，本次独立复核通过；完整圈长谱仍待补证书。

### R5-03：公理白名单门禁存在可复现缺陷

`verify.sh:30` 只匹配审计行的前缀就过滤整行，没有检查该行的公理名称；第 31 行即使发现异常也只警告；第 34 行仍报告成功。[脚本](https://github.com/feixing-Aemeath/erdos-gyarfas-lean4/blob/2bf20e531e3d4551026ddd8cdda441042cfd6db3/verify.sh#L30)

在独立临时目录中，用模拟输出测试原脚本：

```text
'fake' depends on axioms: [FalseIsTrue]
==> All Lean 4 modules built and audited cleanly!
EXIT 0
```

这是脚本缺陷，不表示真实证明含有该公理。应严格解析每项完整公理集合与目标名单，在未知公理、缺项或无法解析时非零退出。本次真实输出已另行执行此检查并通过。

## 5. 学术评价与适用边界

以本次核验的主定理、任意规模归纳和紧性构造为核心，**已有足够内容组织一篇有实质研究工作的本科论文**。论文需清楚解释状态为何充分、转换为何覆盖全部情况，以及模型圈如何回到原图。

原界比较也已对照原始文献：Ducoffe–Dumitru 的极小性采用顶点数、边数的字典序，其原界为 $m\le2n-2$、$3c\ge2n+3$。仓库在所述 $n\ge12$、$n\ge37$ 范围内分别改进常数 4 的比较成立。同时，该文 Lemma 2.1 已包含极小反例每边位于 $2^k+1$ 圈上的结论，Theorem 4.2 已包含单低度顶点版本与原猜想的等价归约；相应形式化、改写与后续推论应注明已有来源。[原始论文](https://arxiv.org/html/2609.28594v1)

本报告支持将核心成果写成研究论文并交由领域专家评阅。发表还需要系统查新、人可读的证明及完整计算材料；本次审计不保证全球首次发现或期刊录用，也不等同于正式同行评审。
