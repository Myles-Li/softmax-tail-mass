#set document(title: "Four samples suffice and three fail for temperature-dependent softmax tail mass")
#set page(paper: "a4", margin: (x: 23mm, top: 23mm, bottom: 22mm),
  header: context if counter(page).get().first()>1 [
    #set text(size: 9pt, fill: rgb("#365469"))
    SOFTMAX TAIL MASS #h(1fr) Optimal recovery from power sums
    #v(3pt)
    #line(length: 100%, stroke: .5pt + rgb("#9bafbb"))
  ],
  footer: context [
    #set text(size: 9pt, fill: rgb("#365469"))
    Research note  /  v1.3 #h(1fr) #counter(page).display("1")
  ])
#set text(font: "Libertinus Serif", size: 11.5pt, lang:"en")
#set par(justify: true, leading: .71em, spacing: 8.4pt)
#let ink=rgb("#11344e")
#let teal=rgb("#00635e")
#show heading: set text(fill:ink)
#show heading.where(level:1): set text(size:17pt)
#show heading.where(level:2): set text(size:12.3pt,fill:teal)
#show link: set text(fill:teal)
#show math.equation.where(block:true): set block(above:7pt,below:7pt)
#let result(body)=block(inset:(x:11pt,y:8pt),fill:rgb("#eef6f5"),stroke:(left:2pt+teal),width:100%,body)
#let divider = line(length:100%,stroke:.6pt+rgb("#a4b8be"))
#text(size: 10pt, fill:teal, weight: "bold")[OFFLINE DISTILLATION  /  APPROXIMATION THEORY]
#v(3pt)
#text(size:22pt,fill:ink,weight:"bold",hyphenate:false)[#set par(justify:false)
Four samples suffice and three fail for temperature-dependent softmax tail mass]
#v(4pt)
#divider

*Abstract.* A teacher scores a fixed training prefix once. Can a student later change the softmax temperature without losing the probability outside the top twenty? We study global power-sum samples including the endpoints, with exact relative head logits and 99,980 tail tokens. Over temperatures from one to two, the minimum number of samples for uniform absolute error 0.01 is four under a specified 16-bit square-root quantizer. Even three exact sums force error above 0.014 for some input, whatever the interior node and decoder. Four rounded sums give error at most 0.00876 by a common linear table followed by clipping and normalization. The same certificate works with four 10-bit logarithmic codes. The lower bound uses integer multiplicities and strictly positive weights. A tangent and chord construction lets the Lean kernel check the table. The formal bounds cover both encoders in real arithmetic.

= 1. What a cache must remember

Heating a softmax preserves the ranking. It also makes many individually unlikely tokens more important in aggregate. One weight of size $a$ and a hundred weights of size $a/100$ have the same sum, yet the latter have ten times the sum of square roots. Saving the missing probability at one temperature loses this distinction. Several fixed normalizers are already used in offline distillation #link("https://github.com/eullm/eullm/pull/427")[by EULLM]. We ask how many measurements suffice when the next temperature is chosen after writing the cache.

Order 100,000 finite logits $z_i$ by decreasing value, breaking ties by token ID. Put $x_i=exp(z_i-z_20)$, $s=1/T in [1/2,1]$, $K=20$, $N=99980$. The first twenty IDs and relative logits are known exactly. Define
$ H(s)=sum_(i<=K) x_i^s >=20, quad R(s)=sum_(i>K) x_i^s, quad P(s)=R(s)/(H(s)+R(s)). $
Every tail weight belongs to $(0,1]$. Choose $m$ distinct global nodes in this inverse-temperature interval including both endpoints. Per row, the only tail information is
$ q_j=floor(200 sqrt(R(s_j))+1/2), quad v_j=(q_j/200)^2. $
The encoder rounds halves upward. No absolute normalization, extra token or adaptive node is supplied. In particular the reader cannot query the teacher. The guarantee concerns all rows and all queries, including queries selected in response to the codes.

#result[*Theorem 1.* The least $m$ for worst absolute error at most $0.01$ is *four*. The inverse temperatures $1/2,5/8,7/8,1$ suffice. With at most three nodes even an arbitrary function of the exact samples and head fails at tolerance $0.014$.]

The distinction between sample count and bit cost matters. A different quantizer achieves the same upper bound in five bytes. The result does not establish an optimal bit budget.

#pagebreak()
= 2. A collision for every interior node

For a fixed observation and query, the compatible probabilities have minimax radius equal to half their diameter. The midpoint of the infimum and supremum attains this radius even for a half-open quantization cell. Any two attainable probabilities separated by more than twice the target tolerance therefore exclude every decoder. We make the samples agree before rounding.

== An integer construction for arbitrary nodes
Let $t_j>0$ be any finite list of sample locations. Choose integers $a_j>=1$, and set $g_j(s)=a_j^(1-s/t_j)$. At query $s$, write $E$ and $O$ for the sums of products over even and odd subsets of the indices, including the empty product in $E$. Thus
$ E-O=product_j (1-g_j(s)), quad E+O=product_j (1+g_j(s)). $
A product for subset $S$ is realized by $product_(j in S)a_j$ copies of the single weight $product_(j in S)a_j^(-1/t_j)$. Let $d=10^(-20s)$, take a positive integer $M$ and a nonnegative integer $p$, and form
$ A=M(E+d O)+p d, quad B=M(O+d E)+p d. $
Multiplication by $d$ scales those weights by $10^(-20)$. Both tails now have exactly $M product_j (1+a_j)+p$ terms. All weights are positive and at most one. At each $t_j$ a factor vanishes and $A=B$. Use twenty unit head weights with the first twenty IDs, and take logarithms for the logits. The tie at one is legal. A common sufficiently small shrinkage of both tails also removes this tie while preserving collisions and any strict gap.

== Two choices cover the continuum
Take nodes $(1/2,t,1)$, and write $(x,y,z)=(g_1(s),g_2(s),g_3(s))$ locally. Use the following parameters. The last column names the larger tail sum.
#align(center,table(columns:7,stroke:none,inset:5pt,align:center,
 table.hline(stroke:.6pt+ink),
 [$t$],[$(a_1,a_2,a_3)$],[$M$],[$p$],[$s$],[$x$],[Larger],
 table.hline(stroke:.4pt+ink),
 [$t>=7/10$],[(32, 45, 64)],[1],[1310],[$3/5$],[$1/2$],[$A$],
 [$t<=7/10$],[(16, 32, 32)],[5],[7415],[$7/8$],[$1/8$],[$B$],
 table.hline(stroke:.6pt+ink)))
In the first row $1.72<=45^(1/7)<=y<=45^(2/5)<=5$ and $5.27<=z=64^(2/5)<=5.28$. In the second $0<y<=32^(-1/4)<0.43$ and $1.54<=z=32^(1/8)<=1.55$. These are integer comparisons after powering. Both counts equal $N$, and $0<d<=10^(-9)=D$.

For the two bounds $z_-,z_+$ in each row, put
$ L(y)=20+p D+M/2 (1+D)(1+x)(1+y)(1+z_+). $
The absolute probability gap is $20 abs(A-B)/((20+A)(20+B))$, whose denominator is at most $L(y)^2$. At both ends of each stated $y$ interval (allow zero for this check),
$ 20 M(1-D)(1-x) abs(1-y)(z_- -1) - 0.028 L(y)^2 > 0. $
This is a concave quadratic on each interval, so the endpoint checks suffice. The exact inequalities are in #raw("crosscheck.py"). Thus the gap exceeds 0.028 throughout. Dropping the third measurement cannot help. This argument also defeats any deterministic postprocessing of the same exact samples.


#pagebreak()
= 3. A single noise budget for two formats

Write $r_j=R(s_j)$ at the four nodes of Theorem 1. We will only require
$ abs(v_j-r_j) <= beta (r_j+1), quad beta=0.0057. quad (1) $
This choice allows for large absolute errors when a moment is large. Near zero the additive term protects against vanishing codes. In the specified format $q_j<65536$ since $sqrt(N)<317$. The normalized square-root error is at most $1/400$. Hence
$ abs(v_j-r_j)<=sqrt(r_j)/200 + 1/160000 <= beta (r_j+1), $
using $2 sqrt(r)<=r+1$. The preimage for integer $q$ is bounded in square-root coordinates by $max(0,(2q-1)/400)$ inclusive and $(2q+1)/400$ exclusive, intersected with the domain.

== A five-byte alternative
Set $b=5057/5000$ and $q=floor(log_b (1+r)+1/2)$. Restore $v=b^q-1$. The half-open cell $q-1/2 <= log_b (1+r) < q+1/2$ assigns ties to the larger code. Hence $(v+1)/(r+1)$ lies between $1/sqrt(b)$ and $sqrt(b) <= 1+beta$, proving (1). For every integer $m>=1$ the exact test is
$ m <= q quad <==> quad b^(2m-1) <= (1+r)^2. $
Integer powers give $b^2031 <= 99981^2 < b^2033$. Thus the maximum code is 1016, attained for $r=99980$. Pack the four codes as successive base-1024 digits, first sample least significant. The result is below $1024^4=256^5$. Five little-endian bytes recover all four codes, saving three tail bytes per row.

== Why approximate a single token?
A uniform absolute approximation to each term could cost $N$ times its error in the sum. A strictly relative approximation at every positive weight would need to resolve an exponent even as the weight tends to zero. We allocate an absolute allowance of order $1/N$ per term in addition to a relative allowance. Both add up to a useful probability bound.

Let $w=x^(1/128)$ for a single tail weight $x$, let $J=(64,80,112,128)$, and write $j$ for an element of $J$. A row $c_k$ of the shared table corresponds to query $k/128$ for each integer $64<=k<=128$. It has four signed rational entries, stored as integers divided by $10^8$. For instance $c_96=10^(-8)(-2423303,27109447,143287204,-68579265)$. The certificate proves
$ abs(sum_(j in J)c_(k j) w^j - w^k) + beta sum_(j in J) abs(c_(k j))(w^j+1/N)
  <= 0.021 (w^k+5/N). quad (2) $
This inequality holds for every $w in [0,1]$. Absolute values on the coefficients account for the worst joint sign pattern of rounding errors. Sum over all tail tokens, then apply (1) and the triangle inequality. If $Y_k=sum_i w_i^k$ over the tail and $V_k=sum_(j in J)c_(k j)v_j$, then
$ abs(V_k-Y_k) <= 0.021(Y_k+5). quad (3) $
This reduction applies to other noise models by changing the second term on the left of (2). Section 5 proves (2) by exact integer computation. Section 4 shows why these 65 pairs of checks control a continuum without requiring a denser row cache.

#pagebreak()
= 4. From the table to every temperature

Write $128s=k+t$ with integer $64<=k<=127$ and $0<=t<=1$, using $k=127$ at $s=1$. Put $C=(1-t)Y_k+t Y_(k+1)$ and $V=(1-t)V_k+t V_(k+1)$. The decoder clips only after interpolating and returns
$ hat(P) = max(0,V)/(H(s)+max(0,V)). $
This takes two rows of global coefficients, four restored sums and the head. The two endpoint rows of each interpolation cell are fixed before seeing any teacher outputs.

== A uniform chord estimate
For $0<w<=1$, the weighted geometric mean $w^t$ lies between the weighted harmonic and arithmetic means of $1,w$. Subtracting the harmonic mean from the arithmetic mean gives
$ 0 <= 1-t+t w-w^t <= (t(1-t)(1-w)^2)/((1-t)w+t) <= (1-w)^2/(4w). $
We use the bound
$ w^63(1-w)^2 <= 0.018(w^65+1/20000). quad (4) $
Here is a short analytic check. Substitute $r=1/w-1$. The desired inequality becomes $r^2<=0.018+0.0000009(1+r)^65$. It is immediate for $0<=r<=0.13$. Otherwise the tangent to $(1+r)^32$ at $r=0.15$ gives
$ (1+r)^32 >= 1.15^32+32 dot 1.15^31(r-0.15) >= 2400 r-278 >= 0. $
Now $0.018+0.0000009(2400 r-278)^2-r^2$ has positive leading coefficient and negative discriminant. This proves (4), also true at zero. Multiplying the mean bound by $w^k$ and using (4), $w^(k+1)<=w^(k+t)$ and $1/20000<=5/N$ yields
$ 0<=C-R(s)<=0.0045(R(s)+5). $
By convex combination in (3), $abs(V-C)<=0.021(C+5)$. Thus, writing $R=R(s)$, $H=H(s)$ and $U=max(0,V)$, we have
$ abs(U-R)<=abs(V-R)<=alpha(R+5), quad alpha=0.0255945. quad (5) $

== Normalization finishes the proof
The square $(R-H/2)^2$ and $H>=20$ give $3H(R+5)<=(H+R)^2$. Also $H+U>=(1-alpha)(H+R)$. Consequently
$ abs(hat(P)-P)=H abs(U-R)/((H+R)(H+U)) <= alpha/(3(1-alpha)) < 0.00876. $
Together with (2) this proves the upper bound. The proof permits large head logits and arbitrarily negative finite tail logits. With known conditional head shares $u_i=x_i^s/H$, the 21-class probabilities are $((1-P)u_i,P)$. Changing only $P$ gives total variation exactly $abs(hat(P)-P)$, by summing the head changes. No individual missing token is recovered.

#pagebreak()
= 5. Reproducible certificates

== Finite proof of the table inequalities
The supplementary file #raw("weights.txt") is part of the construction. It has 65 consecutive rows starting at $k=64$, each in the order $J$. The four sampled rows are coordinate vectors after division by $10^8$. The other rows were suggested by a small linear program minimizing the ratio of the left side of (2) to $3(w^k+5/N)$, using $-ln x$ from 0 through 48 in steps of 0.1 and positive and negative parts of the coefficients. Neither optimality of the fit nor floating-point solver output is assumed.

For each row and sign $sigma in {-1,1}$, form the rational polynomial
$ F(w)=0.021(w^k+5/N) - sigma(sum_j c_(k j) w^j-w^k)
       - beta sum_j abs(c_(k j))(w^j+1/N). $
Both signs must be nonnegative. In the first verification, replace $5/N$ by $1/20000$ and $1/N$ in the noise term by $1/99000$, strengthening the inequality. Clear denominators with the positive multiplier $10^6 dot 10^8 dot 1980000$.

#result[*Prefix test.* On a dyadic cell $[a/d,(a+1)/d]$ expand the scaled polynomial at $w=(a+u)/d$ and multiply by $d^n$, with $n$ its degree bound. Write $b_i$ for the integer coefficients and $S_i=sum_(j=0)^i b_j$. If all $S_i>=0$, the polynomial on the cell is nonnegative since
$ sum_(i=0)^n b_i u^i=(1-u)sum_(i=0)^(n-1) S_i u^i + S_n u^n. $
Otherwise check both halves. A depth limit aborts with an error, never success.]

Starting from the unit interval, #raw("verify.py") ends with 952 accepted cells over the 130 tests. For example the coefficient of $u^j$ contributed by the term $f_i w^i$ is $f_i binom(i,j) a^(i-j) d^(n-i)$. Thus all operations are integer additions and multiplications with known exponents. A separate invocation verifies (4) in six cells.

== Independent arithmetic
#raw("crosscheck.py") instead takes (2) as written, constructs each polynomial afresh and expands it in the Bernstein basis of degree $n$. The monomial $w^i$ has coefficient $binom(r,i)/binom(n,i)$ at index $r>=i$ and zero below, by the binomial theorem. All basis functions are nonnegative. Bisect by repeated adjacent averaging, retaining the left and right edges of the resulting triangle in the corresponding orders. This is midpoint subdivision, equivalently the binomial expansion under the two affine changes of variable. Common positive factors clear denominators. The independent run accepts 386 cells for (2) and four for (4).

The prefix and Bernstein checks include $w=0,1$. For the upper bound we may pad shorter tails by zeros without changing a positive-order sum. The lower bound uses actual positive weights.

#pagebreak()
= 6. How far the guarantee travels

*Population and temperature.* With the same head size, Theorem 1 holds for any tail count from 98,670 to 99,980. In Section 2 the larger unpadded count is 98,670. Decreasing common padding keeps the difference fixed and reduces the two denominators. For the upper bound one may append zeros as in Section 5. More generally that bound needs only at most 99,980 tail entries and $H>=20$. Replacing the interval by $[a,2a]$ in inverse temperature for any $a>0$ scales all nodes by $2a$ by the bijection $x mapsto x^(2a)$. For these cases with the matching lower bound, four samples are optimal for every tolerance from 0.00876 to 0.014 inclusive.

*Additional tokens.* For $N=99980$, if supervision singles out a true next token outside the top twenty, one may reserve one of the common padding entries for it. Its score and identity then agree in both rows. Removing its weight from the reported tail and adding it to the known group only increases the probability gap, since the two full denominators stay fixed. The upper bound applies to the smaller unknown tail. More generally, a normalization constant at a new temperature can supply another measurement and changes the lower-bound model.

== Using a preferred interpolator safely
For a query let $l=max(0,(U-5alpha)/(1+alpha))$ and $u=(U+5alpha)/(1-alpha)$. By (5), $l<=R<=u$. Write $f(r)=r/(H+r)$ and $eta=0.00876$. Every $r in [l,u]$ satisfies the premise of the normalization bound with this same $U$. Thus the interval
$ [ f(u)-eta, f(l)+eta ] ∩ [0,1] $
contains $f(U)$. Projecting *any* proposed probability onto it preserves the guarantee, with no extra per-row measurement. This lets an implementation use a simple interpolator on typical inputs and limit its errors on exceptional ones. It adds computation and need not improve empirical error.

== A two-level failure of log-cubic interpolation
Use twenty unit head weights and a tail of four ones and 99,976 copies of $(7/40)^8$. At query $s=3/4$ the true tail sum is $4+99976(7/40)^6$, and $P<0.256$. Write $A,B,C,D$ for the four sums in order. Cubic interpolation of $ln R$ in inverse temperature has coefficients $(-1,4,4,-1)/6$ here. Its restored estimate $Z$ satisfies
$ Z^6=B^4 C^4/(A D) > (15/2)^6. $
The inequality holds both with the exact sums and after square-root coding, whose integers are $(1978,904,424,404)$. Direct rational comparisons appear in #raw("crosscheck.py"). Hence either prediction exceeds $15/55$ and misses the truth by over 0.016. The obstruction concerns this particular interpolation rule. Section 2 is the separate decoder-independent result.

#pagebreak()
= 7. Implementation and cost

== Precise inputs and finite arithmetic
The theorem uses real logits and exact head information. Table entries are rational, so exact decoding for rational $s,H$ is immediate with rational arithmetic. A stable floating implementation subtracts the highest scaled head logit from both groups before dividing. This avoids exponent overflow but gives no exact rounding guarantee at cell boundaries.

The optional reference path in #raw("intervals.py") accepts rational relative logits and rational queries. To enclose $exp(-x)$ for $x>=0$, start with
$ max(0,1-x/2^m) <= exp(-x/2^m) <= 1/(1+x/2^m). $
These inequalities follow from $exp(y)>=1+y$. Round outward on a binary grid and square $m$ times with outward rounding. At write time use gaps divided by eight and raise the results to powers $4,5,7,8$. Add the intervals with multiplicities. Accept a node only when both bounds have the same code. The integer tests square the nonnegative rounding thresholds, including the equality case. The implementation increases precision and reports failure if it cannot certify the prescribed cell.

At read time compute $U$ exactly and bound the scaled head and tail separately using the largest head logit. The probability increases with the tail and decreases with the head mass. Return the midpoint only when its enclosing interval has width at most $10^(-6)$. This costs at most another $5 times 10^(-7)$ in probability. The fallback is designed for auditing, with no claim about throughput. For a relative head logit error at most $delta$ at fixed IDs, reference scale and tail codes, $H$ changes by a factor between $exp(-s delta)$ and $exp(s delta)$. The logistic derivative is at most $1/4$, so the additional scalar error is at most $s delta/4$. This does not cover head reordering, shifted tail measurements or the full head distribution.

*A rounding diagnostic.* For $r=6553029368291227/2^60$, the exact test in Section 3 gives code 1. On our binary64 run the logarithm-based encoder returned 0. This is a code discrepancy, with no implication that the probability tolerance failed. For supplied rational sums, #raw("encode_exact_sums") uses the exact comparisons. It cannot correct errors already present in the sums.

== What is paid once and what is paid again?
A fixed temperature, even a different one known in advance per row, needs one sum and two bytes in the original format. If only this query is needed, saving its probability directly is simpler still. The four-field formats add six or three bytes per position, respectively 6 or 3 GB per billion positions per write or full read. These figures exclude IDs, head values, alignment and indexing. If the twentieth score is known, one exponential per tail item at scale $1/8$ and five multiplications produce the required powers. One still pays for reductions, top selection and possibly a second read. The shared table uses 1,040 bytes as signed 32-bit integers. Decoding requires head normalization, four field restorations and a small linear combination. The compact format adds packing and powers or a lookup table.

For $B$ passes, write $W$ for additional preprocessing and writing cost, $D$ for per-pass extra reads and decoding, $F$ for the cost of an avoided teacher pass. Against one initial pass and $B-1$ repeats, reuse pays only if $W+B D<(B-1)F$, under additive accounting. Hidden-state storage plus an output-head multiplication is another baseline. Selective recomputation adds the frequency-weighted fallback cost. A student's own logits and normalization may dominate in all cases. No timing advantage follows from the sample count.

#pagebreak()
= 8. Numerical checks

We compare scalar errors in percentage points on 129 inverse temperatures $128/256,129/256,...,1$, including all table knots and their midpoints. Each row uses its own exact-in-model relative head. The replay uses binary64 arithmetic, including for the reference sums. The inputs are 46 deliberately difficult rows, 128 additional synthetic rows (seed 896351) and 16 consecutive GPT-2 positions. The last group uses the first 16 full 50,257-way logit rows from the #link("https://huggingface.co/datasets/karpathy/llmc-starter-pack/tree/3f334304c1d7897581792d5e982ed7f86b69f468")[public llm.c 124M debug state], read by byte range. We retain the smaller vocabulary as-is. These positions are correlated. Neither they nor the additional synthetic rows were used to fit the table. The guarded variant was added after the initial replay.

#align(center,table(columns:(1fr,auto,auto,auto,auto),align:(left,right,right,right,right),
 inset:(x:5pt,y:4pt),stroke:none,
 table.hline(stroke:.7pt+ink),
 [*Rule*],[*Stress*],[*Synthetic*],[*GPT-2*],[*GPT-2 p95*],
 table.hline(stroke:.45pt+ink),
 [Single preplanned query],[0.0360],[0.0341],[0.0210],[0.0113],
 [Linear in $R$],[23.1544],[15.0030],[7.3939],[5.7219],
 [Linear in $ln R$],[7.0537],[2.2673],[2.2036],[1.7335],
 [Cubic in $ln R$],[1.7899],[0.2312],[0.1246],[0.0651],
 [Cubic in stored $P$],[4.0466],[5.8894],[3.3829],[1.9051],
 [Cubic in $ln(1+R)$],[1.8527],[0.8316],[0.1152],[0.0670],
 table.hline(stroke:.45pt+ink),
 [Table, four 16-bit fields],[0.4030],[0.3044],[0.1329],[0.0463],
 [Table, four 10-bit fields],[0.5126],[0.3313],[0.1517],[0.1245],
 [Guarded log cubic, 16-bit],[0.5581],[0.2312],[0.1246],[0.0651],
 table.hline(stroke:.7pt+ink)))
#text(size:10pt)[*Table 1.* Columns two through four report the largest absolute error. The last is the nearest-rank 95th percentile across the 2,064 GPT-2 row-query pairs. All methods except the preplanned oracle use the same four locations. The guard uses the original eight bytes. Results are descriptive.]

Linear and log-cubic rules use the original square-root fields, flooring sums at $1/160000$ before taking logs. The probability and $ln(1+R)$ baselines instead use four uniformly spaced 16-bit codes in their respective value ranges, with cubic interpolation in $s$ and clipping as needed. The oracle gets the requested temperature at write time for each test. It cannot answer all the queries from the same two bytes. A genuinely fixed target requires no interpolation at all.

Log cubic is competitive on the real sample. Its largest error there is below the table's, although its 95th percentile is higher. The stress set includes the two-level counterexample found during development. Log cubic exceeds one percentage point on 37 stress queries. The guarded rule removes these violations. Its worst stress error is larger than the table's. The program prints the worst row, query, reference and prediction for every rule. For zero-based rows 4 and 6, which give the two table maxima on GPT-2, #raw("audit.py") checks both encodings against outward-rounded enclosures at the four nodes and bounds the reference probability at the observed maximizing query. These data do not show an improvement in student loss, calibration, task accuracy or training time.


#pagebreak()
= 9. Relation to prior work

== Teacher supervision
#link("https://aclanthology.org/2025.acl-long.885/")[Anshumann et al. (ACL 2025, §3.2)] studied a single residual category and reported a gap to full supervision. #link("https://aclanthology.org/2025.acl-long.181/")[Peng et al. (ACL 2025)] found limited benefit from adaptive temperature in their pretraining experiments. #link("https://arxiv.org/abs/2601.03195")[Flouro and Chadwick, §2] discuss why truncated probabilities cannot simply be powered. #link("https://arxiv.org/abs/2605.10407")[Nie et al.] treat identified sets for censored top-$K$ data and highlight perturbations as a limitation. #link("https://arxiv.org/abs/2610.15589")[The Gradient That Top-k Distillation Never Computes] analyzes the effect of truncation on supervision. Our estimated scalar concerns only the mass of the omitted set.

#link("https://github.com/eullm/eullm/blob/49bcc3b2f533beaaf5980d5fe2ecb7ec7037fd9f/docs/adr-001-offline-distillation.md")[EULLM ADR-001, part 4], and #link("https://github.com/eullm/eullm/pull/427")[PR 427] already specify three full-vocabulary fp32 log normalizers for $T=1,2,4$, together with top logits. Given exact absolute head logits and $log Z_T=ln sum_i exp(z_i/T)$, one computes the tail fraction as $1-sum_(i<=K) exp(z_i/T-log Z_T)$. These twelve bytes answer a different menu. Section 10 checks what that ideal menu leaves unresolved. #link("https://github.com/marin-community/marin/pull/11727")[Marin draft 11727] separately includes the actual token and restricts cached temperature. #link("https://github.com/AI-Hypercomputer/maxtext/pull/4056")[MaxText PR 4056] addresses normalization within the selected support.

The public description and #link("https://acceptodds.com/papers/iclr2027-54569")[author responses] for #link("https://openreview.net/forum?id=WwkitMBhxH")[Training-Sufficient Supervision, ICLR 2027 submission 54569] describe Theorem 1 as a dimension result for fixed linear caches preserving a gradient field for fixed targets. Our measurements allow nonlinear rounding and changing targets, with scalar approximation loss. We could not verify the complete revised manuscript. No claim about all its results or about acceptance is intended.

== Power sums and optimal recovery
Normalizing $sqrt(x_i)$ by $R(1/2)$ on the tail yields probabilities whose power sums of order $2s$ determine $R(s)$ given this scale. #link("https://arxiv.org/abs/0904.2477")[Harremoës] studies the joint range of Rényi entropies. For finite equal-weight coordinates, #link("https://doi.org/10.1007/s10208-025-09718-6")[Acevedo, Blekherman, Debus and Riener, Theorem 2.4] describe Vandermonde boundaries for integer exponents and credit #link("https://doi.org/10.1112/plms/s3-9.3.432")[Ursell] for real exponents. We rely on their historical account. Here the scale itself may be rounded, the weights are capped, and the observation points are design variables.

With arbitrary positive measures instead, #link("https://arxiv.org/abs/1306.4872")[Dette and Schorning, Lemma 2.1] give extremal principal representations under Chebyshev-system assumptions for exact moments. The duality between moment matching and approximation is standard, for example #link("https://arxiv.org/abs/2104.07317")[Wu and Yang, §2.2]. #link("https://arxiv.org/abs/2401.15178")[Brown and Grabovsky] study extrapolation of completely monotone functions with interval data. Our construction uses a finite integer realization for each possible interior node, and (2) pays for rounding before summing and normalizing. Neither the parity expansion nor approximation duality by itself is the contribution.

#pagebreak()
= 10. Additional checks and scope

== A fixed menu outside the design interval
Consider the three temperatures $1,2,4$ from Section 9. Let the head consist of twenty unit weights. For $j=0,...,4$ take weights $(255/(256 dot 4^j))^4$ with counts four times the respective entries of
$ (1,277,5460,21568,16384). $
Give the even levels to one tail and the odd levels to the other. Add 12,600 copies of $2^(-64)$ to each. Both lengths are 99,980. At $s=p/4$ the difference of sums equals
$ 4(255/256)^p r^(-4) (r-1)(r-4)(r-16)(r-256), quad r=4^p. $
Thus the full partition sums agree for $p=1,2,4$. At $p=3$, the probabilities are approximately 0.315700 and 0.465750. Their gap is strictly above 0.15 by integer arithmetic. This tests exact values at the stated menu, with a common head and a common logit origin. It does not evaluate software, finite-precision leaks, real model quality or other temperature choices. In particular $T=4$ is outside Theorem 1.

== Verification boundary
The accompanying #raw("Collision.lean") proves the obstruction with arbitrary real decoders on exact triples, including realization as a list of 99,980 nonpositive relative logits and a common twenty-unit head. The rounded obstruction follows by composition in Lean. Assigning sorted token IDs is explained in the text. The auxiliary menu check covers counts and cross-products.

In #raw("Bounds.lean"), #raw("TableReplay.decode_bound") and #raw("Compact.decode_bound") give error at most $0.00876$ for the square-root and logarithmic formats. Both take the exact head sum and $s$, with row index $n=min(63,floor(128s-64))$ starting at zero and fraction $128s-64-n$. At $s=1$ they use the final row. The compact reader receives five bytes. Section 11 describes the kernel checks. The bounds concern exact arithmetic. Software execution, hardware rounding and the empirical comparisons are outside these proofs.

== Open boundaries
The threshold result leaves the minimax error at a given sample count undetermined. Moving the two required endpoints, adapting measurements to a row, or encoding arbitrary features changes the problem. For other population sizes and tolerances, Section 2 supplies a family of potential lower bounds and (2) gives a test for an upper bound. A deployment study would need disjoint corpora and students, storage and computation measured together, and a comparison to fixed or predetermined temperatures and full-head recomputation.

#divider
#text(size:10pt)[*Reproducibility and disclosure.* All mathematical witnesses, numerical coefficients and verification programs are included in the accompanying repository. Public model outputs are referenced separately. AI assistance was used in the derivation, programming, verification and drafting. The checks are internal. No external peer review is implied.]

#pagebreak()
= 11. A sparse certificate for kernel checking

Version 1.2 used a native computation to verify the finite part of (2), adding a compiler trust assumption. The prefix test in Section 5 has few cells but expands high powers into dense coefficient lists. For version 1.3 we use more cells and keep the six terms sparse. Each cell requires just two signed integer comparisons after checking the order of its endpoints.

== One line below each signed term

For either sign in Section 5 use (2) with its original constants. Put $D=65536$ and $X=D w$. Multiply $F(X/D)$ by $10^4 dot 10^8 dot 99980 dot D^128$. Each term becomes $c D^(128-j) X^j$, where $c$ is an integer and $0<=j<=128$. Keep equal powers as separate terms when the query coincides with a sample.

Consider a cell $[a,b]$ in the $X$ coordinate with integer endpoints $0<=a<b<=D$. Let $m=floor((a+b)/2)$. For a nonnegative coefficient replace $X^j$ by its tangent at $m$,
$ L_j (X)=m^j+j m^(j-1)(X-m), quad j>=1, quad L_0 (X)=1. $
For a negative coefficient replace $X^j$ by the chord joining its endpoint values. The tangent lies below the power and the chord above it by standard convexity inequalities (see #link("https://web.stanford.edu/~boyd/cvxbook/")[Boyd and Vandenberghe, _Convex Optimization_, Chapter 3]). After multiplication by the signed coefficient, both replacements give lower bounds. The sum of the replacements is affine. If it is nonnegative at $a$ and $b$, the original polynomial is nonnegative throughout the cell. At either endpoint the chord equals the power, so no division is needed.

#result[*Why the tangent inequality holds.* At degree one there is equality. For $j>=1$, the difference $X^(j+1)-L_(j+1) (X)$ equals
$ X (X^j-L_j (X)) + j m^(j-1)(X-m)^2. $
Induction gives nonnegativity. To obtain the chord inequality at $X$, take the tangent at $X$ and average its two endpoint inequalities with the weights representing $X$.]

== From integer comparisons to a query

#raw("segments.py") proposes successive right endpoints by binary search. The proof only needs strictly increasing endpoints from 0 to $D$ and both comparisons on every cell. A row with either list incomplete fails. The 130 lists use 5,939 cells in total. The largest pair, at exponent 70, uses 149. These counts refer to this construction and carry no optimality claim.

Lean checks each row by kernel reduction with #raw("decide +kernel"). The lists are embedded in the proof. The argument through #raw("table_verified") depends on no Python output or native evaluation axiom. For the five-byte format the exact threshold, ratio, capacity and byte round trip feed the same bound (3).

== Ten comparisons in place of a logarithm

Given a rational sum, exact comparison requires only rational arithmetic. Start with the half-open integer range $[0,1024)$ and test its midpoint $m$ using Section 3. Keep the upper half on success and the lower half otherwise. The test is equivalent to $q>=m$, including equality. Each step preserves membership and halves the range. After ten tests the only remaining code is $q$. The theorem #raw("Compact.store_eq") identifies the resulting bytes with the logarithmic definition. Thus #raw("Compact.search_bound") gives the same error guarantee.

The final decoder theorems use only the standard Lean axioms listed in #raw("lean-results.txt"). We did not run a second, independent proof kernel.
