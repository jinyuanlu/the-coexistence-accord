# The Coexistence Accord in Lean 4

[English](../README.md) · [中文](../README.zh-CN.md) · [日本語](../README.ja.md)

These proofs test interpretations of the three articles. The Accord itself remains unchanged. Review dates, default allocations, and standing commitments are hypotheses in the models. They require separate agreement.

## What happens if a resource agreement expires?

A rule against taking away an existing means of survival cannot, on its own, produce a missing supply. Distinguish the last allocation, what each party actually receives without a new deal, and what they could obtain under a new agreement.

In [CharterContinuity.lean](CharterContinuity.lean), `guaranteed_iff` proves a sharp condition. If either side may refuse a new proposal, a lawful rule keeps both parties above their floors for **every** ballot exactly when the no-deal flows already cover both floors. If a controlled cutoff is itself a new act, `no_authorized_cut` rules it out when it would take a previously protected party below its floor. Whether nonrenewal counts as a cutoff is an interpretive question.

Suppose 100 units are available per period and each party needs 35. The last allocation was 50/50. Without renewal the flows are 50/20. There are 30 unassigned units, but only 15 more are needed on the second side. A previously authorized, reliable supply of those 15 would cover the gap. It is an ongoing commitment. A one-time reserve of 150 covers exactly ten periods of this deficit. No commitment follows from the mere presence of spare capacity.

### Can a transition period make exit safe?

[CharterExit.lean](CharterExit.lean) assumes the service can cover the gap while it runs. If the provider may stop permanently at period D, both floors are guaranteed exactly when the fallback alone covers every period from D onward. A permanent gap of 15 requires service every period. This says nothing about who owes that service.

Even if every path eventually recovers, recovery can come one period after any fixed deadline. Waiting for evidence has a limit too. Two paths can look identical through the day of exit, then one falls short for just one period. A rule based only on observed flows can guarantee both safety and eventual exit exactly when every admissible path eventually shows a finite history that rules out all unsafe continuations allowed by the model. If sufficiency always persists once achieved and is eventually reached, the first sufficient period works.

If stopping is classified as both a unilateral internal choice and an attributable loss, `private_exit_iff` rules out a lawful decision rule when stopping drops a party below its floor. The proof leaves that classification open.

### What is a veto worth when skills disappear?

In [CharterBargaining.lean](CharterBargaining.lean), a plant yields 100 units under joint operation. Each side needs 35. Without a deal, A gets 20. H can get 40 elsewhere or 60 by restarting the plant if it still has a trained crew. Both can veto a new deal. At 50/50, H strictly prefers refusal with the crew and acceptance without it.

The last offer matters. With complete information, one final offer, and acceptance on ties, the following splits are equilibria. Each cell lists **H / A**.

| H's restart capability | A makes the offer | H makes the offer |
| --- | --- | --- |
| Available | 60 / 40 | 65 / 35 |
| Lost | 40 / 60 | 65 / 35 |

When A makes the offer, retaining a crew can be worth 20 to H even if it never operates the plant. When H makes the offer, the same capability adds nothing to H's share in this example. With at least one spare unit, even a responder who rejects ties can be won over for at most one extra unit. The articles do not assign the last offer to either party.

### Who will pay to keep the crew?

[CharterMaintenance.lean](CharterMaintenance.lean) looks inside one civilization. Two beneficiaries each gain 10 from the crew's 20-unit bargaining advantage. Each would pay 6 to keep it for one period. Both must agree for the payments to go through. Each gains 4 net when they agree.

* **Simultaneous signatures.** If each expects the other to decline, neither can secure the benefit alone. In a horizon of N periods, any number of funded periods from zero to N can occur in a pure subgame-perfect equilibrium. An announcement that leaves both free to reconsider cannot rule out immediate failure.
* **A binding conditional offer.** One beneficiary commits its share for a response window. The other sees the offer before deciding. Accepting earns 4 now and preserves the option to continue. Knowing this, the first party offers. All N periods are funded in every pure subgame-perfect equilibrium of this game. Each new period still requires fresh consent.

This is one voluntary funding arrangement a civilization could choose internally. The Accord imposes no duty to maintain the crew.

### Must we agree on who decides before we can agree?

[CharterJurisdiction.lean](CharterJurisdiction.lean) separates a ruling about authority from a decision on one act. If **every** ruling needs a new ruling authorizing it, even unanimous votes at every level give no finite justification. Letting a rule certify itself leaves both “valid” and “invalid” consistent with the same equation. A finite justification reaches an independently accepted basis, such as a procedure the parties already adopted. Requiring a fresh vote at every level is an extra premise.

Suppose one proposed use of power respects Article I. H considers the allocation domestic, while A considers it shared. H can decline under either reading. If both consent, both readings permit approval without settling ownership. If H agrees and A objects, approval can violate III and rejection can violate II. Leaving the question unresolved grants no veto and confers no permission. Delay itself can have consequences.

The general result, `total_iff`, concerns procedures that must answer **every** pair of votes. For protected acts, such a procedure can respect all three articles exactly when its pre-vote information determines the applicable scope. Its responses to the two split votes reveal whose consent is decisive.

### 中文

**资源协议到期后，第一约还能保证什么？** 若双方都可以拒绝新提案，要在所有表态组合下维持双方的存续底线，充要条件是没有新协议时实际可持续取得的资源已经足够。若断供本身是可归责的主动行为，第一约仍禁止把原本达标的一方降到底线以下。如何认定到期断供，取决于对“剥夺”的解释。

每期总量 100，双方各需 35。原来各得 50，到期后只能分别取得 50 和 20。闲置的 30 不自动产生取得资源的权利。若双方事先授权从中持续补足 15，便能填平缺口。这是一项持续承诺。若只有一次性储备 150，就只能补足十期。模型只检验这些条件的后果，未增订条款。

**过渡期能保证安全退出吗？** [退出模型](CharterExit.lean)假设原服务只要继续就能补足缺口。若供给方从第 D 期起可永久退出，双方始终达标的充要条件是从第 D 期起，每一期都能靠其余来源达标。若每期都缺 15，就每期都需要补足。这个事实本身不能决定谁负有供给义务。

即便每条路径最终都能自给，自给时间仍可能比任何预定期限晚一期。改为观察达标后再退出，也可能遇到两条截至当天完全相同的路径，其中一条恰好在次期短缺一次。只凭供给记录，想同时保证安全和最终退出，充要条件是每条允许的路径迟早都会出现一段有限记录，足以排除模型允许的所有不安全后续。如果最终一定达标且达标后不会再跌破底线，首次达标就可以退出。

若把停止服务同时认定为供给方可以单独决定的内部事务，以及可归责的剥夺行为，那么只要停供会让一方跌破底线，就没有决策规则能同时满足三约（`private_exit_iff`）。如何认定停供，仍是解释上的选择。

**失去技能会改变否决权的价值吗？** [议价模型](CharterBargaining.lean)中，合作发电可得 100，双方各需 35。谈不拢时，AI 可得 20，人类可从别处获得 40。若保留了能及时接管的团队，人类还可选择自行运营，净得 60。面对同一个五五分方案，保留团队的人类会拒绝，失去团队的人类会接受。两种情况下都有权拒绝。

若双方知情，只能提出一次最终报价，收益相同时接受，AI 报价时，人类保留团队可分得 60，失去团队只能分得 40。哪怕团队从未上岗，保留它也能多得 20。若由人类报价，两种情况下人类都分得 65。三约没有规定谁掌握最终报价权。以上讨论只涉及对新合作的否决，既有义务和主动破坏另行判断。

**谁来出钱保留接管能力？** [维护模型](CharterMaintenance.lean)考察同一文明内部的两个受益方。假设上一例的 20 单位议价收益由双方平分。保留团队每期需要双方各出 6，双方都签才扣款，每方净得 4。一旦中断，剩余期限内无法恢复。

双方同时签时，如果都预期对方不签，单独签也无法保住团队。在任意有限的 N 期里，维持 0 到 N 期都可能是均衡。先发表可以反悔的意向声明，仍然可能无人签约。若一方先在答复期内锁定自己的出资承诺，另一方看到后再决定，后者接受就能净得 4，前者预见这一点也愿意先签。在这个模型的所有纯策略子博弈精炼均衡中，团队都能维持 N 期。每期仍需重新同意，三约不强制任何文明保留团队。

**决定谁有权决定，也要先达成共识吗？** [管辖权模型](CharterJurisdiction.lean)区分了两件事。若每次认定权限都必须先获得更高一层的新授权，即使每层全票赞成，也无法给出有限的授权证明。让规则自己批准自己，同样容许“有效”和“无效”两种解释。有限证明需要追溯到一个独立承认的起点，例如双方已经接受的程序。逐层重新授权是额外假设。

具体行动有时可以先决定。假设某次用电符合第一约，争议只在于这份电由人类独自支配还是双方共管。人类不愿用，两种解释都允许不执行。双方都同意，两种解释都允许执行，无须先裁定归属。唯独人类赞成、AI 反对时，放行可能违反第三约，否决可能违反第二约。“未决”本身不授予否决权或行动许可，拖延也可能带来实际损失。

若要求对所有表态组合都作出合规裁决，`total_iff` 给出了充要条件。在符合第一约的前提下，表态前掌握的信息须足以确定管辖权。检验一个程序如何处理两种相反的分歧，就能反推出它实际把决定权交给了谁。

### 日本語

**資源協定の期限が切れたら、第一条は何を保証できるか。** どちらも新しい提案を拒否できる場合、どのような意思表示の組み合わせでも双方の存続条件を満たせるのは、新たな合意がなくても得られる供給だけで双方の必要量をまかなえる場合に限り、その場合には必ず満たせる。供給の停止自体が一方の意思による行為なら、それまで満たしていた相手の存続条件を奪うことは第一条で禁じられる。契約の満了をどう扱うかは「奪う」の解釈にかかっている。

毎期の総量が 100、双方の必要量が各 35 とする。従来は各 50 を得ていたが、満了後には 50 と 20 しか得られない。未配分の 30 があっても、使用権が自動的に発生するわけではない。毎期 15 を補う事前の合意と確実な供給があれば不足を埋められる。これは継続的な約束である。一度限りの備蓄 150 では十期分しか補えない。ここで検討したのはモデルの仮定であり、条文に変更はない。

**移行期間を設ければ安全に撤退できるか。** [撤退モデル](CharterExit.lean)では、サービスを続ければ不足を補えると仮定する。供給側が第 D 期以降いつでも永久に撤退できる場合、双方の存続を保証するための必要十分条件は、第 D 期以降のすべての期に、ほかの供給源だけで双方の必要量を満たせることだ。毎期 15 足りなければ毎期補う必要がある。それだけでは誰が供給義務を負うかは決まらない。

どの経路でもいずれ自給できるとしても、あらかじめ決めた期限より一期遅れる可能性がある。撤退当日まで供給実績が同じでも、一方の経路でだけ翌期に一度不足するかもしれない。供給実績だけに基づく判断で安全と将来の撤退をともに保証できる必要十分条件は、どの経路でもいつか、それまでの記録からモデル上あり得る危険な展開をすべて排除できることだ。いずれ必要量を満たし、その後は決して下回らないなら、初めて満たした時点で撤退できる。

供給停止を、供給側が単独で決められる内政上の選択と、供給側に責任を帰せる行為の両方に分類する場合、停止によって一方が必要量を下回ると、三条すべてを満たす決定規則は存在しない（`private_exit_iff`）。この分類自体は解釈に委ねられる。

**技能を失うと拒否権の価値は変わるか。** [交渉モデル](CharterBargaining.lean)では、共同運転で得られる総量を 100、双方の必要量を各 35 とする。交渉が決裂すれば、AI は 20、人類は別の供給源から 40 を得られる。人類がすぐに運転を引き継げる人員を確保していれば、自主運転で差し引き 60 を得る選択肢もある。同じ折半案でも、人員がいれば断り、いなければ受け入れる。拒否権はどちらの場合も残る。

双方が条件をすべて把握し、提示は一度限りで、同じ利益なら受け入れるとする。AI が条件を提示する場合、人類の取り分は人員がいれば 60、いなければ 40 になる。一度も出動しなくても人員を確保する価値は 20 ある。人類が提示する場合はどちらも 65 になる。三条はどちらが最終提案を行うかを定めていない。ここで扱うのは新たな協力を断る場合に限る。

**運転を引き継げる人員を誰が維持するのか。** [維持費のモデル](CharterMaintenance.lean)では、同じ文明の中で二者が交渉上の利益 20 を等分する。毎期それぞれ 6 を負担し、双方が署名した場合だけ決済する。各自の純利益は 4 となる。いったん途絶えると残りの期間は能力を回復できないと仮定する。

同時に署名を決める場合、相手が断ると見込めば、一方だけが署名しても人員を維持できない。有限の N 期のうち、維持できる期間が 0 期から N 期までのどれでも均衡になり得る。撤回可能な意思表示を先にしても、双方が断る可能性は残る。一方が回答期限まで撤回できない条件付きの支払いを約束し、それを見て相手が決める場合、受け入れれば相手は 4 を得る。それを見越して提案側も署名する。このモデルのすべての純粋戦略の部分ゲーム完全均衡で N 期にわたり人員を維持できる。毎期新たな同意が必要で、三条が人員の維持を義務付けることはない。

**誰が決めるかを決めるにも合意が要るのか。** [管轄のモデル](CharterJurisdiction.lean)では、権限の判断と個別の行為を分ける。権限を判断するたびに上位の新たな承認を必要とすれば、すべての段階で全員が賛成しても、有限の手順では正当化できない。規則が自らを承認する仕組みでは「有効」と「無効」のどちらも成り立つ。有限の根拠を示すには、双方がすでに受け入れた手続きなど、この連鎖とは独立した出発点が要る。毎回上位の承認を求めること自体が追加の仮定である。

第一条を満たす電力利用について、人類の専決事項か共同事項かが争われているとする。人類が望まなければ、どちらの解釈でも見送れる。双方が賛成なら、帰属を確定せずに実行を認められる。人類が賛成し AI が反対する場合だけは、許可すると第三条に、拒否すると第二条に反し得る。未決という判断は拒否権も実行の許可も与えない。

あらゆる賛否の組み合わせについて三条を満たす裁定を下すには、第一条を満たす行為であれば、表決前の情報から管轄を特定できることが必要十分である（`total_iff`）。賛否が分かれる二通りの場合の判定から、実際に誰が決定権を持つかが分かる。

## Reproduce the checks

With Lean 4.19.0, run the following from the repository root. Only the Lean standard library is required.

```sh
cd lean
lake build
lake env lean Audit.lean
lake env lean --run Cases.lean
```

The build checks 125 named theorems and 23 additional examples. [Audit.lean](Audit.lean) reports the axioms used by each named theorem. [Cases.lean](Cases.lean) prints the regression table for the 256 combinations of authority labels, protection status and binary decision rules.

| Source | Questions and key results |
| --- | --- |
| [Core](CharterCore.lean) | Which classifications admit a lawful rule? `realizable_iff` and `agenda_iff`. What survives a finite sequence of transfers? `all_finite_transfers`. |
| [Independence](CharterIndependence.lean) | Remove each article in turn, hold the agenda fixed, and test all ballots. Also examines deadlock. |
| [Symmetry](CharterSymmetry.lean) | Relabeling the two civilizations preserves lawfulness. Symmetry allows unequal allocations. |
| [Discretion](CharterDiscretion.lean) | Consent as a necessary condition versus consent as sufficient authorization for protected joint acts. |
| [Finite checks](CharterFinite.lean) | Enumerate all 16 binary decision tables for each of 16 issue profiles. |
| [Time](CharterTime.lean) | Current-period protection can destroy a feasible future. `extension_iff` characterizes when a safe continuation exists. |
| [Review](CharterReview.lean) | A fixed review date cannot guarantee resources for the next period. The amendment procedure is a candidate rule. |
| [Continuity](CharterContinuity.lean) | No-deal flows, controlled cutoffs, the least standing supplement and the limits of a finite reserve. |
| [Exit](CharterExit.lean) | Fixed deadlines (`robust_iff`, `no_uniform_deadline`), observation-based exit (`adaptive_iff`, `no_adaptive_exit`, `lasting_exit`) and the classification of withdrawal (`private_exit_iff`). |
| [Bargaining](CharterBargaining.lean) | Outside options and vetoes (`deal_iff`, `swing_vote`), final offers (`final_offer`, `tie_bound`) and the value of keeping a capability (`retain_iff`, `proposer_invariant`). |
| [Maintenance](CharterMaintenance.lean) | Voluntary funding over a finite horizon (`simultaneous_runs`, `sequential_runs`), nonbinding announcements (`talk_can_fail`) and the cost of an unsuccessful offer (`strict_failure_iff`). |
| [Jurisdiction](CharterJurisdiction.lean) | Finite authority chains (`finite_iff`), self-reference (`self_reference`), total procedures (`total_iff`) and individual decisions under disputed jurisdiction (`partial_iff`, `all_scopes_iff`). |

## Assumptions

The model has two parties, one divisible resource measured in whole units, fixed thresholds and authentic votes on the same proposal. Internal sovereignty means the owner's decision controls a purely internal choice. Article I is read as a non-waivable constraint on attributable losses. A fresh joint allocation requires both parties' consent. The classification of an act and the identities of affected parties are inputs.

The time model uses finite stock without replenishment. The continuity model distinguishes recurrent supply from a one-time reserve. It assumes the specified flows are physically delivered. It cannot establish whether a source is reliable, who owns a resource, or whether the parties will agree.

The exit model fixes the fallback path independently of the provider's decisions. The service adds a nonnegative flow. Observations include the current fallback. Any future help must be modeled explicitly. The criterion for an adaptive rule concerns logical existence and makes no claim that every such rule can be computed.

The bargaining model treats refusal of a fresh proposal as leaving the outside options in place. It assumes more net output is preferred and restricts proposals to splits meeting both floors. This extra restriction does not follow from Article I alone. A training cost is paid before negotiations and accounted for separately. The model does not settle ownership, breach of contract, or whether withholding existing access counts as deprivation.

The maintenance model assumes complete information, equal positive net gains, a known finite horizon, no discounting and no recovery after a lapse within that horizon. A lone signer may incur preparation costs. With zero such cost, declining against a decline is only a weak best response. The model assumes reliable settlement and an observable, binding offer in the sequential game. It does not explain how to enforce the offer or predict which equilibrium parties will select.

The jurisdiction model considers three exclusive scopes, domestic to H, domestic to A, or shared. A common outcome for one ballot means some lawful rule permits it under each interpretation. Unanimity need not compel implementation. The model cannot establish an initial mandate or guarantee that an unresolved dispute will end.

[The Coexistence Accord](../README.md) · Original creator **JinYuan Lu** · [License for the text](../LICENSE.md)
