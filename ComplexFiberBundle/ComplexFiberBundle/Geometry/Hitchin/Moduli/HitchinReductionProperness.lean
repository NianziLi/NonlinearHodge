import ComplexFiberBundle.Geometry.GaugeTheory.HitchinTransportCompactness
import ComplexFiberBundle.Geometry.Hitchin.Moduli.HitchinJointProperness
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import ComplexFiberBundle.Geometry.Hitchin.Moduli.HitchinJointProperness
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Properness through a reference compact reduction -/

noncomputable section

open Filter Set
open scoped Topology

namespace NonlinearHodge.PaperGeometry.HitchinSlice

section Reduction

variable {G X R : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace R] [MulAction G R]

/-- Moving a local section at the reference reduction gives a local
section at each reduction in its orbit. -/
theorem local_sections_of_smul_orbit [ContinuousConstSMul G R] (r₀ : R)
    (transitive : ∀ r : R, ∃ g : G, g • r₀ = r)
    (s : R → G) (continuous_s : ContinuousAt s r₀)
    (lifts : ∀ᶠ r in 𝓝 r₀, s r • r₀ = r) :
    ∀ r : R, ∃ t : R → G, ContinuousAt t r ∧ ∀ᶠ z in 𝓝 r, t z • r₀ = z := by
  intro r
  obtain ⟨g,gr⟩ := transitive r
  have center : g⁻¹ • r = r₀ := by rw [← gr,inv_smul_smul]
  have hc : Tendsto (fun z : R => g⁻¹ • z) (𝓝 r) (𝓝 r₀) := by
    simpa only [center] using ((continuous_const_smul g⁻¹).continuousAt (x := r)).tendsto
  refine ⟨fun z => g * s (g⁻¹ • z), ?_, ?_⟩
  · exact continuousAt_const.mul (continuous_s.comp_of_eq (f := fun z : R => g⁻¹ • z)
      (continuous_const_smul _).continuousAt center)
  · filter_upwards [hc.eventually lifts] with z hz
    change s (g⁻¹ • z) • r₀ = g⁻¹ • z at hz
    rw [mul_smul,hz,smul_inv_smul]

/-- A continuous equivariant choice of reductions transfers properness
from the group preserving one reduction to the full gauge group. Both
ends of a transporter are moved to the reference reduction using
continuous local lifts. -/
theorem properSMul_of_equivariant_reduction
    (r : X → R) (continuous_r : Continuous r) (equivariant : ∀ (g : G) (x : X), r (g • x) = g • r x)
    (r₀ : R) (sections : ∀ a : R, ∃ s : R → G, ContinuousAt s a ∧ ∀ᶠ b in 𝓝 a, s b • r₀ = b)
    [ProperSMul (MulAction.stabilizer G r₀) X] : ProperSMul G X := by
  apply properSMul_iff_continuousSMul_ultrafilter_tendsto.mpr
  refine ⟨inferInstance,?_⟩
  intro F y x limits
  have hx : Tendsto (Prod.snd : G × X → X) F (𝓝 x) :=
    continuous_snd.continuousAt.tendsto.comp limits
  have hy : Tendsto (fun q : G × X => q.1 • q.2) F (𝓝 y) :=
    continuous_fst.continuousAt.tendsto.comp limits
  obtain ⟨sx,cx,gx⟩ := sections (r x)
  obtain ⟨sy,cy,gy⟩ := sections (r y)
  let source : G × X → G := fun q => sx (r q.2)
  let target : G × X → G := fun q => sy (r (q.1 • q.2))
  have slimit : Tendsto source F (𝓝 (sx (r x))) := cx.tendsto.comp (continuous_r.continuousAt.tendsto.comp hx)
  have tlimit : Tendsto target F (𝓝 (sy (r y))) := cy.tendsto.comp (continuous_r.continuousAt.tendsto.comp hy)
  let K := MulAction.stabilizer G r₀
  let k₀ : G × X → G := fun q => (target q)⁻¹ * q.1 * source q
  have good : ∀ᶠ q in F, k₀ q ∈ K := by
    filter_upwards [(continuous_r.continuousAt.tendsto.comp hx).eventually gx,
      (continuous_r.continuousAt.tendsto.comp hy).eventually gy] with q hq hq'
    change k₀ q • r₀ = r₀
    change source q • r₀ = r q.2 at hq
    change target q • r₀ = r (q.1 • q.2) at hq'
    dsimp only [k₀]
    rw [mul_smul,mul_smul,hq,← equivariant,← hq',inv_smul_smul]
  classical
  let k : G × X → K := fun q => if h : k₀ q ∈ K then ⟨k₀ q,h⟩ else 1
  have kvalue : ∀ᶠ q in F, (k q : G) = k₀ q := good.mono fun q h => by simp only [k,dif_pos h]
  let sourceX : G × X → X := fun q => (source q)⁻¹ • q.2
  let targetX : G × X → X := fun q => (target q)⁻¹ • (q.1 • q.2)
  have nearS : Tendsto sourceX F (𝓝 ((sx (r x))⁻¹ • x)) := slimit.inv.smul hx
  have nearT : Tendsto targetX F (𝓝 ((sy (r y))⁻¹ • y)) := tlimit.inv.smul hy
  let normalized : G × X → K × X := fun q => (k q,sourceX q)
  have near : Tendsto (fun q : K × X => (q.1 • q.2,q.2)) (F.map normalized)
      (𝓝 ((sy (r y))⁻¹ • y,(sx (r x))⁻¹ • x)) := by
    rw [Ultrafilter.coe_map,tendsto_map'_iff]
    apply (nearT.prodMk_nhds nearS).congr'
    filter_upwards [kvalue] with q hq
    change (targetX q,sourceX q) = ((k q : G) • sourceX q,sourceX q)
    refine Prod.ext ?_ rfl
    change targetX q = (k q : G) • sourceX q
    rw [hq]
    dsimp only [k₀,sourceX,targetX]
    rw [mul_smul,mul_smul,smul_inv_smul]
  obtain ⟨a,ha,limK⟩ := (properSMul_iff_continuousSMul_ultrafilter_tendsto.mp
    (inferInstance : ProperSMul K X)).2 (F.map normalized) _ _ near
  rw [Ultrafilter.coe_map,tendsto_map'_iff] at limK
  have ka : Tendsto (fun q => (k q : G)) F (𝓝 (a : G)) :=
    continuous_subtype_val.continuousAt.tendsto.comp limK
  refine ⟨sy (r y) * (a : G) * (sx (r x))⁻¹, ?_, ?_⟩
  · change (sy (r y) * (a : G) * (sx (r x))⁻¹) • x = y
    rw [mul_smul,mul_smul,show (a : G) • ((sx (r x))⁻¹ • x) = (sy (r y))⁻¹ • y from ha,
      smul_inv_smul]
  · apply ((tlimit.mul ka).mul slimit.inv).congr'
    filter_upwards [kvalue] with q hq
    rw [hq]
    dsimp only [k₀]
    simp [mul_assoc]

end Reduction

section BoundedRemainder

variable {X Y W : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The weak norm bound and an elliptic estimate give a strong norm
bound for transporters, uniformly for a convergent family of operators. -/
theorem bounded_transporters_of_bounded_remainder
    (A : X →L[ℂ] Y) (J : X →L[ℂ] W) {C : NNReal}
    (estimate : ∀ v, ‖v‖ ≤ C * (‖A v‖ + ‖J v‖))
    (Aseq : ℕ → X →L[ℂ] Y) (limits : Tendsto Aseq atTop (𝓝 A))
    (g : ℕ → X) (inKernel : ∀ n, Aseq n (g n) = 0)
    {R : ℝ} (weakBound : ∀ n, ‖J (g n)‖ ≤ R) :
    ∃ B : ℝ, ∀ n, ‖g n‖ ≤ B := by
  let δ : ℝ := (2 * ((C : ℝ) + 1))⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have scaled : (C : ℝ) * δ ≤ 1 / 2 := by
    dsimp [δ]
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity : 0 < 2 * ((C : ℝ) + 1))).mpr
    linarith
  have small : Tendsto (fun n => ‖A - Aseq n‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero] using ((tendsto_const_nhds (x := A)).sub limits).norm
  have near : ∀ᶠ n in atTop, ‖A - Aseq n‖ < δ := small.eventually_lt_const hδ
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp near
  have tail (n : ℕ) (hn : N ≤ n) : ‖g n‖ ≤ 2 * (C : ℝ) * R := by
    have bound : ‖A (g n)‖ ≤ δ * ‖g n‖ := calc
      ‖A (g n)‖ = ‖(A - Aseq n) (g n)‖ := by simp [inKernel n]
      _ ≤ ‖A - Aseq n‖ * ‖g n‖ := (A - Aseq n).le_opNorm _
      _ ≤ δ * ‖g n‖ := mul_le_mul_of_nonneg_right (hN n hn).le (norm_nonneg _)
    have h₁ := mul_le_mul_of_nonneg_left (add_le_add bound (weakBound n)) C.coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_right scaled (norm_nonneg (g n))
    simp only [mul_add,← mul_assoc] at h₁
    linarith [estimate (g n)]
  obtain ⟨B,hB⟩ := (Set.finite_range (fun j : Fin N => ‖g j.val‖)).bddAbove
  refine ⟨max B (2 * (C : ℝ) * R),fun n => ?_⟩
  by_cases h : n < N
  · exact (hB ⟨⟨n,h⟩,rfl⟩).trans (le_max_left _ _)
  · exact (tail n (le_of_not_gt h)).trans (le_max_right _ _)

variable [CompleteSpace X]

/-- Properness from compact transporters with a uniformly bounded
weak norm and closed gauge range. For a compact-form gauge group the
weak bound can come from its action on the fibers. -/
theorem properSMul_of_bounded_remainder_over_base
    {K Config B : Type*} [Group K] [PseudoMetricSpace K] [PseudoMetricSpace Config]
    [T2Space Config] [MulAction K Config] [ContinuousSMul K Config] [TopologicalSpace B] [T2Space B]
    (π : Config → B) (π_cont : Continuous π) (invariant : ∀ (k : K) x, π (k • x) = π x)
    (A : {q : Config × Config // π q.1 = π q.2} → X →L[ℂ] Y) (continuous_A : Continuous A)
    (J : X →L[ℂ] W) (compact : IsCompactOperator J)
    (estimate : ∀ q, ∃ C : NNReal, ∀ v, ‖v‖ ≤ C * (‖A q v‖ + ‖J v‖))
    (gauge : K → X) (embedding : Topology.IsEmbedding gauge) (closed : IsClosed (range gauge))
    (weakBound : ∃ R : ℝ, ∀ g, ‖J (gauge g)‖ ≤ R)
    (transport : ∀ (g : K) x, A ⟨(g • x,x),invariant g x⟩ (gauge g) = 0) :
    ProperSMul K Config := by
  constructor
  let f : K × Config → Config × Config := fun q => (q.1 • q.2,q.2)
  apply isProperMap_of_convergent_subsequences f (continuous_smul.prodMk continuous_snd)
  intro u y limits
  let pairs : Set (Config × Config) := {q | π q.1 = π q.2}
  have isClosedPairs : IsClosed pairs := isClosed_eq (π_cont.comp continuous_fst) (π_cont.comp continuous_snd)
  have hy : y ∈ pairs := isClosedPairs.mem_of_tendsto limits
    (Eventually.of_forall fun n => invariant (u n).1 (u n).2)
  let y' : pairs := ⟨y,hy⟩
  let q : ℕ → pairs := fun n => ⟨f (u n),invariant (u n).1 (u n).2⟩
  have nearQ : Tendsto q atTop (𝓝 y') := tendsto_subtype_rng.2 limits
  have nearA : Tendsto (A ∘ q) atTop (𝓝 (A y')) := continuous_A.continuousAt.tendsto.comp nearQ
  obtain ⟨C,hC⟩ := estimate y'
  obtain ⟨radius,weak⟩ := weakBound
  let g : ℕ → X := fun n => gauge (u n).1
  have inKernel (n : ℕ) : (A ∘ q) n (g n) = 0 := transport (u n).1 (u n).2
  obtain ⟨bound,strong⟩ := bounded_transporters_of_bounded_remainder (A y') J hC (A ∘ q)
    nearA g inKernel (fun n => weak (u n).1)
  have residual := residual_zero_of_operator_convergence (A y') (A ∘ q) nearA g strong inKernel
  obtain ⟨v,_,φ,mono,nearG⟩ := exists_strong_subseq_of_compact_remainder (A y') J compact hC
    g ⟨bound,strong⟩ residual
  obtain ⟨h,eh⟩ : v ∈ range gauge := closed.mem_of_tendsto nearG
    (Eventually.of_forall fun n => ⟨(u (φ n)).1,rfl⟩)
  have first : Tendsto (fun n => (u (φ n)).1) atTop (𝓝 h) :=
    embedding.tendsto_nhds_iff.mpr (eh.symm ▸ nearG)
  have second : Tendsto (fun n => (u (φ n)).2) atTop (𝓝 y.2) :=
    continuous_snd.continuousAt.tendsto.comp (limits.comp mono.tendsto_atTop)
  exact ⟨(h,y.2),φ,mono,by simpa only [Function.comp_def,Prod.mk.eta] using first.prodMk_nhds second⟩

end BoundedRemainder

section CompactValued

open MeasureTheory

variable {K X W V S : Type*} [NormedAddCommGroup W] [NormedAddCommGroup V]

/-- Pointwise membership in a compact matrix group bounds the weak
norm of the gauge on a finite-volume surface. -/
theorem weak_bound_of_pointwise_compact
    [MeasurableSpace S] (μ : Measure S) [IsFiniteMeasure μ] (A : Set V) (compact : IsCompact A)
    (gauge : K → X) (J : X → W) (eval : X → S → V)
    (pointwise : ∀ g s, eval (gauge g) s ∈ A)
    (integrable : ∀ g, Integrable (fun s => ‖eval (gauge g) s‖ ^ 2) μ)
    (comparison : ∀ g, ‖J (gauge g)‖ ^ 2 ≤ ∫ s, ‖eval (gauge g) s‖ ^ 2 ∂μ) :
    ∃ R : ℝ, ∀ g, ‖J (gauge g)‖ ≤ R := by
  obtain ⟨c,hc⟩ := (compact.image continuous_norm).bddAbove
  let B := max c 0
  refine ⟨μ.real univ * B ^ 2 + 1,?_⟩
  intro g
  have bound : ∀ s, ‖eval (gauge g) s‖ ^ 2 ≤ B ^ 2 := by
    intro s
    have h : ‖eval (gauge g) s‖ ≤ B :=
      (hc ⟨eval (gauge g) s,pointwise g s,rfl⟩).trans (le_max_left _ _)
    exact pow_le_pow_left₀ (norm_nonneg _) h _
  have upper : ‖J (gauge g)‖ ^ 2 ≤ μ.real univ * B ^ 2 :=
    (comparison g).trans (by
      rw [← smul_eq_mul, ← integral_const]
      exact integral_mono (integrable g) (integrable_const _) bound)
  nlinarith only [upper,sq_nonneg (‖J (gauge g)‖ - 1 / 2)]

/-- A gauge range specified by a pointwise closed condition is closed
in any topology with continuous evaluations. -/
theorem isClosed_gaugeRange_of_pointwise_condition
    [TopologicalSpace X] (gauge : K → X) (eval : S → X → V)
    (continuous_eval : ∀ s, Continuous (eval s))
    (A : Set V) (closed : IsClosed A)
    (rangeGauge : range gauge = {g | ∀ s, eval s g ∈ A}) :
    IsClosed (range gauge) := by
  rw [rangeGauge]
  have eq : {g | ∀ s, eval s g ∈ A} = ⋂ s, eval s ⁻¹' A := by ext g; simp
  rw [eq]
  exact isClosed_iInter fun s => closed.preimage (continuous_eval s)

end CompactValued

section JointGauge

variable {G H X B R : Type*} [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G]
  [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace R]
  [MulAction G X] [MulAction H B] [ContinuousSMul G X]

/-- For the joint gauge action, base properness and properness of the
subgroup preserving a reference compact reduction suffice when the
kernel action has continuous equivariant reductions and local lifts. -/
theorem properSMul_of_base_and_compact_reductions
    (p : G →* H) (π : X → B) (π_cont : Continuous π)
    (equivariance : ∀ g x, π (g • x) = p g • π x)
    (sections : ∀ h : H, ∃ s : H → G, ContinuousAt s h ∧ ∀ᶠ b in 𝓝 h, p (s b) = b)
    [ProperSMul H B] [MulAction p.ker R]
    (r : X → R) (r_cont : Continuous r) (r_equiv : ∀ (g : p.ker) x, r (g • x) = g • r x)
    (r₀ : R) (reductionSections : ∀ a : R, ∃ s : R → p.ker, ContinuousAt s a ∧
      ∀ᶠ b in 𝓝 a, s b • r₀ = b)
    [ProperSMul (MulAction.stabilizer p.ker r₀) X] : ProperSMul G X := by
  letI : ProperSMul p.ker X := properSMul_of_equivariant_reduction r r_cont r_equiv r₀ reductionSections
  exact properSMul_of_base_and_kernel p π π_cont equivariance sections

end JointGauge

end NonlinearHodge.PaperGeometry.HitchinSlice
