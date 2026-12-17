import ComplexFiberBundle.Analysis.Elliptic.HitchinEllipticEstimates
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.ProperAction.Basic

/-! # Compactness of determinant-one transporters with an elliptic estimate -/

noncomputable section

open Filter
open scoped Topology

namespace NonlinearHodge.PaperGeometry.HitchinSlice

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- A bounded sequence with vanishing limiting residual has a convergent
subsequence in the domain norm. Compactness of the remainder provides
the subsequence, and the estimate gives strong convergence. -/
theorem exists_strong_subseq_of_compact_remainder
    (A : X →L[ℂ] Y) (J : X →L[ℂ] Z) (compact : IsCompactOperator J) {C : NNReal}
    (estimate : ∀ x, ‖x‖ ≤ C * (‖A x‖ + ‖J x‖)) (u : ℕ → X)
    (bounded : ∃ R : ℝ, ∀ n, ‖u n‖ ≤ R)
    (residual : Tendsto (fun n => A (u n)) atTop (𝓝 0)) :
    ∃ x : X, A x = 0 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x) := by
  obtain ⟨R,bound⟩ := bounded
  have inCompact (n : ℕ) : J (u n) ∈ closure (J '' Metric.closedBall 0 R) :=
    subset_closure ⟨u n, by simpa only [Metric.mem_closedBall,dist_zero_right] using bound n,rfl⟩
  have compactLinear : IsCompactOperator (J : X →ₗ[ℂ] Z) := compact
  obtain ⟨z,_,φ,mono,limJ⟩ := (compactLinear.isCompact_closure_image_closedBall R).tendsto_subseq inCompact
  let T := A.prod J
  have emb := isClosedEmbedding_prod_of_estimate A J estimate
  have lim : Tendsto (fun n => T (u (φ n))) atTop (𝓝 (0,z)) :=
    (residual.comp mono.tendsto_atTop).prodMk_nhds limJ
  obtain ⟨x,eq⟩ : (0,z) ∈ Set.range T := emb.isClosed_range.mem_of_tendsto lim
    (Eventually.of_forall (fun n => ⟨u (φ n),rfl⟩))
  refine ⟨x,congrArg Prod.fst eq,φ,mono,emb.tendsto_nhds_iff.mpr ?_⟩
  rw [eq]
  exact lim

omit [CompleteSpace X] in
/-- Operators converging in operator norm give the same limiting
equation on a bounded sequence of their kernels. -/
theorem residual_zero_of_operator_convergence (A : X →L[ℂ] Y) (Aseq : ℕ → X →L[ℂ] Y)
    (limits : Tendsto Aseq atTop (𝓝 A)) (u : ℕ → X) {R : ℝ}
    (bound : ∀ n, ‖u n‖ ≤ R) (inKernel : ∀ n, Aseq n (u n) = 0) :
    Tendsto (fun n => A (u n)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have near : Tendsto (fun n => ‖A - Aseq n‖ * R) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero,zero_mul] using ((tendsto_const_nhds (x := A)).sub limits).norm.mul_const R
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) near
  calc
    ‖A (u n)‖ = ‖(A - Aseq n) (u n)‖ := by simp [inKernel n]
    _ ≤ ‖A - Aseq n‖ * ‖u n‖ := (A - Aseq n).le_opNorm _
    _ ≤ ‖A - Aseq n‖ * R := mul_le_mul_of_nonneg_left (bound n) (norm_nonneg _)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Determinant-one intertwiners are bounded in the domain norm when a
nonzero intertwiner of the limiting equation is invertible at the
chosen fiber. This is the stability input in the elliptic argument. -/
theorem bounded_determinant_one_transporters
    (A : X →L[ℂ] Y) (J : X →L[ℂ] Z) (compact : IsCompactOperator J) {C : NNReal}
    (estimate : ∀ x, ‖x‖ ≤ C * (‖A x‖ + ‖J x‖))
    (ev : X →ₗ[ℂ] Matrix ι ι ℂ) (continuous_ev : Continuous ev)
    (stable : ∀ x, A x = 0 → x ≠ 0 → (ev x).det ≠ 0)
    (Aseq : ℕ → X →L[ℂ] Y) (limits : Tendsto Aseq atTop (𝓝 A))
    (g : ℕ → X) (inKernel : ∀ n, Aseq n (g n) = 0)
    (determinant : ∀ n, (ev (g n)).det = 1) :
    ∃ R : ℝ, ∀ n, ‖g n‖ ≤ R := by
  by_contra unbounded
  have witness (n : ℕ) : ∃ j ≥ n, (n : ℝ) + 1 < ‖g j‖ := by
    by_contra! h
    obtain ⟨R,hR⟩ := (Set.finite_range (fun j : Fin n => ‖g j.val‖)).bddAbove
    apply unbounded
    refine ⟨max R ((n : ℝ) + 1), fun j => ?_⟩
    by_cases hj : j < n
    · exact le_trans (hR ⟨⟨j,hj⟩,rfl⟩) (le_max_left _ _)
    · exact le_trans (h j (le_of_not_gt hj)) (le_max_right _ _)
  choose j hj hsize using witness
  have jlim : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  let c : ℕ → ℝ := fun n => ‖g (j n)‖⁻¹
  let a : ℕ → X := fun n => (c n : ℂ) • g (j n)
  have cnonneg (n : ℕ) : 0 ≤ c n := inv_nonneg.mpr (norm_nonneg _)
  have normA (n : ℕ) : ‖a n‖ = 1 := by
    change ‖(c n : ℂ) • g (j n)‖ = 1
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (cnonneg n)]
    exact inv_mul_cancel₀ (ne_of_gt (lt_trans (by positivity) (hsize n)))
  have clim : Tendsto c atTop (𝓝 0) := by
    refine squeeze_zero cnonneg (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [one_div] using
      one_div_le_one_div_of_le (by positivity : 0 < (n : ℝ) + 1) (hsize n).le
  have kernelA (n : ℕ) : Aseq (j n) (a n) = 0 := by simp [a,inKernel]
  have alim := residual_zero_of_operator_convergence A (Aseq ∘ j) (limits.comp jlim) a
    (fun n => (normA n).le) kernelA
  obtain ⟨x,hx,φ,hφ,near⟩ := exists_strong_subseq_of_compact_remainder A J compact estimate a
    ⟨1,fun n => (normA n).le⟩ alim
  have hnorm : ‖x‖ = 1 := tendsto_nhds_unique near.norm (by
    simpa only [Function.comp_apply,normA] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)))
  have nz : x ≠ 0 := by intro eq; simp [eq] at hnorm
  have dlimit : Tendsto (fun n => (ev (a (φ n))).det) atTop (𝓝 ((ev x).det)) :=
    continuous_ev.matrix_det.continuousAt.tendsto.comp near
  have dsmall : Tendsto (fun n => (ev (a (φ n))).det) atTop (𝓝 0) := by
    have hp : Tendsto (fun n => (c (φ n) : ℂ) ^ Fintype.card ι) atTop (𝓝 0) := by
      have h := Complex.continuous_ofReal.continuousAt.tendsto.comp (clim.comp hφ.tendsto_atTop)
      simpa only [Function.comp_apply,Complex.ofReal_zero,zero_pow (Fintype.card_ne_zero)] using h.pow (Fintype.card ι)
    convert hp using 1
    funext n
    simp [a,Matrix.det_smul,determinant]
  exact stable x hx nz (tendsto_nhds_unique dlimit dsmall)

/-- With the determinant constraint at every fiber, the extracted
strong limit is again a determinant-one transporter for the limiting
equation. -/
theorem exists_determinant_one_limit
    {S : Type*} (basePoint : S)
    (A : X →L[ℂ] Y) (J : X →L[ℂ] Z) (compact : IsCompactOperator J) {C : NNReal}
    (estimate : ∀ x, ‖x‖ ≤ C * (‖A x‖ + ‖J x‖))
    (ev : S → X →ₗ[ℂ] Matrix ι ι ℂ) (continuous_ev : ∀ s, Continuous (ev s))
    (stable : ∀ x, A x = 0 → x ≠ 0 → (ev basePoint x).det ≠ 0)
    (Aseq : ℕ → X →L[ℂ] Y) (limits : Tendsto Aseq atTop (𝓝 A))
    (g : ℕ → X) (inKernel : ∀ n, Aseq n (g n) = 0)
    (determinant : ∀ s n, (ev s (g n)).det = 1) :
    ∃ x : X, A x = 0 ∧ (∀ s, (ev s x).det = 1) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (g ∘ φ) atTop (𝓝 x) := by
  obtain ⟨R,bound⟩ := bounded_determinant_one_transporters A J compact estimate
    (ev basePoint) (continuous_ev basePoint) stable Aseq limits g inKernel (determinant basePoint)
  obtain ⟨x,hx,φ,mono,near⟩ := exists_strong_subseq_of_compact_remainder A J compact estimate g
    ⟨R,bound⟩ (residual_zero_of_operator_convergence A Aseq limits g bound inKernel)
  refine ⟨x,hx,?_,φ,mono,near⟩
  intro s
  have hs := (continuous_ev s).matrix_det.continuousAt.tendsto.comp near
  exact tendsto_nhds_unique hs (by
    change Tendsto (fun n => (ev s (g (φ n))).det) atTop (𝓝 1)
    simpa only [determinant] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1)))

section Properness

/-- A continuous map is proper if sequences whose images converge
have preimage subsequences converging in the domain. -/
theorem isProperMap_of_convergent_subsequences
    {P R : Type*} [PseudoMetricSpace P] [TopologicalSpace R] [SequentialSpace R] [T2Space R]
    (f : P → R) (continuous_f : Continuous f)
    (extract : ∀ (u : ℕ → P) (y : R), Tendsto (f ∘ u) atTop (𝓝 y) →
      ∃ x : P, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x)) :
    IsProperMap f := by
  have limitImage {u : ℕ → P} {x : P} {y : R} {φ : ℕ → ℕ} (mono : StrictMono φ)
      (hx : Tendsto (u ∘ φ) atTop (𝓝 x)) (hy : Tendsto (f ∘ u) atTop (𝓝 y)) :
      f x = y :=
    tendsto_nhds_unique (continuous_f.continuousAt.tendsto.comp hx) (hy.comp mono.tendsto_atTop)
  apply isProperMap_iff_isClosedMap_and_compact_fibers.mpr
  refine ⟨continuous_f, ?_, ?_⟩
  · intro S hS
    apply isSeqClosed_iff_isClosed.mp
    intro v y hv hy
    choose u hu eq using hv
    have lim : Tendsto (f ∘ u) atTop (𝓝 y) := (funext eq : f ∘ u = v).symm ▸ hy
    obtain ⟨x,φ,mono,near⟩ := extract u y lim
    exact ⟨x, hS.mem_of_tendsto near (Eventually.of_forall fun n => hu (φ n)),
      limitImage mono near lim⟩
  · intro y
    apply IsSeqCompact.isCompact
    intro u hu
    have lim : Tendsto (f ∘ u) atTop (𝓝 y) := by
      convert tendsto_const_nhds using 1
      funext n
      exact hu n
    obtain ⟨x,φ,mono,near⟩ := extract u y lim
    exact ⟨x,limitImage mono near lim,φ,mono,near⟩

/-- The determinant-one gauge action is proper once its transport
equation, elliptic estimate, and stability criterion are available.
The operator need only be defined on the closed set of pairs that
can be compared by a gauge transformation. -/
theorem properSMul_of_determinant_one_transporters_on_closed_pairs
    {G Config S : Type*} [Group G] [PseudoMetricSpace G] [PseudoMetricSpace Config]
    [T2Space Config] [MulAction G Config] [ContinuousSMul G Config]
    (pairs : Set (Config × Config)) (closed : IsClosed pairs)
    (pair_mem : ∀ (g : G) x, (g • x,x) ∈ pairs)
    (A : pairs → X →L[ℂ] Y) (continuous_A : Continuous A)
    (J : X →L[ℂ] Z) (compact : IsCompactOperator J)
    (estimate : ∀ q : pairs, ∃ C : NNReal,
      ∀ v, ‖v‖ ≤ C * (‖A q v‖ + ‖J v‖))
    (ev : S → X →ₗ[ℂ] Matrix ι ι ℂ) (continuous_ev : ∀ s, Continuous (ev s)) (basePoint : S)
    (gauge : G → X) (embedding : Topology.IsEmbedding gauge)
    (rangeGauge : Set.range gauge = {v | ∀ s, (ev s v).det = 1})
    (transport : ∀ (g : G) x, A ⟨(g • x,x),pair_mem g x⟩ (gauge g) = 0)
    (stable : ∀ (q : pairs) v, A q v = 0 → v ≠ 0 → (ev basePoint v).det ≠ 0) :
    ProperSMul G Config := by
  constructor
  let f : G × Config → Config × Config := fun q => (q.1 • q.2,q.2)
  apply isProperMap_of_convergent_subsequences f (continuous_smul.prodMk continuous_snd)
  intro u y limits
  have hy : y ∈ pairs := closed.mem_of_tendsto limits
    (Eventually.of_forall fun n => pair_mem (u n).1 (u n).2)
  let y' : pairs := ⟨y,hy⟩
  let pairSeq : ℕ → pairs := fun n => ⟨f (u n),pair_mem (u n).1 (u n).2⟩
  have limitPair : Tendsto pairSeq atTop (𝓝 y') := tendsto_subtype_rng.2 limits
  obtain ⟨C,estimateY⟩ := estimate y'
  let g : ℕ → X := fun n => gauge (u n).1
  have detG (s : S) (n : ℕ) : (ev s (g n)).det = 1 := by
    have mem : g n ∈ Set.range gauge := ⟨(u n).1,rfl⟩
    rw [rangeGauge] at mem
    exact mem s
  obtain ⟨v,_,limitDet,φ,mono,limitG⟩ := exists_determinant_one_limit basePoint (A y') J compact estimateY
    ev continuous_ev (stable y') (A ∘ pairSeq) (continuous_A.continuousAt.tendsto.comp limitPair)
    g (fun n => transport (u n).1 (u n).2) detG
  obtain ⟨h,eh⟩ : v ∈ Set.range gauge := by rwa [rangeGauge]
  have first : Tendsto (fun n => (u (φ n)).1) atTop (𝓝 h) :=
    embedding.tendsto_nhds_iff.mpr (eh.symm ▸ limitG)
  have second : Tendsto (fun n => (u (φ n)).2) atTop (𝓝 y.2) :=
    continuous_snd.continuousAt.tendsto.comp (limits.comp mono.tendsto_atTop)
  exact ⟨(h,y.2),φ,mono,by simpa only [Function.comp_def,Prod.mk.eta] using first.prodMk_nhds second⟩

/-- The determinant-one gauge action is proper once its transport
equation, elliptic estimate, and stability criterion are available.
Configurations in the two limits may have varying base complex
structures. -/
theorem properSMul_of_determinant_one_transporters
    {G Config S : Type*} [Group G] [PseudoMetricSpace G] [PseudoMetricSpace Config]
    [T2Space Config] [MulAction G Config] [ContinuousSMul G Config]
    (A : Config × Config → X →L[ℂ] Y) (continuous_A : Continuous A)
    (J : X →L[ℂ] Z) (compact : IsCompactOperator J)
    (estimate : ∀ q : Config × Config, ∃ C : NNReal,
      ∀ v, ‖v‖ ≤ C * (‖A q v‖ + ‖J v‖))
    (ev : S → X →ₗ[ℂ] Matrix ι ι ℂ) (continuous_ev : ∀ s, Continuous (ev s)) (basePoint : S)
    (gauge : G → X) (embedding : Topology.IsEmbedding gauge)
    (rangeGauge : Set.range gauge = {v | ∀ s, (ev s v).det = 1})
    (transport : ∀ (g : G) x, A (g • x,x) (gauge g) = 0)
    (stable : ∀ (q : Config × Config) v, A q v = 0 → v ≠ 0 → (ev basePoint v).det ≠ 0) :
    ProperSMul G Config :=
  properSMul_of_determinant_one_transporters_on_closed_pairs Set.univ isClosed_univ
    (fun _ _ => Set.mem_univ _) (A ∘ Subtype.val) (continuous_A.comp continuous_subtype_val)
    J compact (fun q => estimate q.val) ev continuous_ev basePoint gauge embedding rangeGauge
    transport (fun q => stable q.val)

/-- The kernel gauge action preserves the base curve. Its transporter
operator compares configurations on the same curve, while this common
base point can vary along the sequence. -/
theorem properSMul_of_determinant_one_transporters_over_base
    {G Config B S : Type*} [Group G] [PseudoMetricSpace G] [PseudoMetricSpace Config]
    [T2Space Config] [MulAction G Config] [ContinuousSMul G Config]
    [TopologicalSpace B] [T2Space B]
    (π : Config → B) (π_cont : Continuous π) (invariant : ∀ (g : G) x, π (g • x) = π x)
    (A : {q : Config × Config // π q.1 = π q.2} → X →L[ℂ] Y) (continuous_A : Continuous A)
    (J : X →L[ℂ] Z) (compact : IsCompactOperator J)
    (estimate : ∀ q : {q : Config × Config // π q.1 = π q.2}, ∃ C : NNReal,
      ∀ v, ‖v‖ ≤ C * (‖A q v‖ + ‖J v‖))
    (ev : S → X →ₗ[ℂ] Matrix ι ι ℂ) (continuous_ev : ∀ s, Continuous (ev s)) (basePoint : S)
    (gauge : G → X) (embedding : Topology.IsEmbedding gauge)
    (rangeGauge : Set.range gauge = {v | ∀ s, (ev s v).det = 1})
    (transport : ∀ (g : G) x, A ⟨(g • x,x),invariant g x⟩ (gauge g) = 0)
    (stable : ∀ (q : {q : Config × Config // π q.1 = π q.2}) v, A q v = 0 → v ≠ 0 → (ev basePoint v).det ≠ 0) :
    ProperSMul G Config :=
  properSMul_of_determinant_one_transporters_on_closed_pairs {q | π q.1 = π q.2}
    (isClosed_eq (π_cont.comp continuous_fst) (π_cont.comp continuous_snd)) invariant
    A continuous_A J compact estimate ev continuous_ev basePoint gauge embedding rangeGauge transport stable

end Properness

end NonlinearHodge.PaperGeometry.HitchinSlice
