import ComplexFiberBundle.Geometry.HodgeVariation.LocalSquareDecay
import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicBaseChange
noncomputable section
open Set Filter LieAlgebra MeasureTheory
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι L : Type*} [TopologicalSpace X]
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas X ι} {J : AdjointFrames j L} {P : HiggsData J}



open LinearizedHodge RotateSemiharmonicLift.HiggsData


open CurveStokes

variable {α : Type*} (i : α → ι) (W : α → Set ℂ)
    (hw : ∀ a, IsCompact (W a))
    (hc : ∀ x : X, ∃ a, x ∈ (j.e (i a)).source ∧ j.e (i a) x ∈ interior (W a))

include hc in
theorem vanishing_on_cover {k : ι} {K : Set ℂ} (hK : IsCompact K)
    (hk : K ⊆ (j.e k).target) {f : ℕ → ℂ → ℂ}
    (h : ∀ a D, IsCompact D → D ⊆ (overlap j k (i a)).source →
      overlap j k (i a) '' D ⊆ W a → Vanishing D f) :
    Vanishing K f := by
  apply Vanishing.of_local hK
  intro z hz
  obtain ⟨a,ha,ha'⟩ := hc ((j.e k).symm z)
  let T := overlap j k (i a)
  have hzT : z ∈ T.source := ⟨hk hz,ha⟩
  have hn : T.source ∩ T ⁻¹' W a ∈ 𝓝 z :=
    inter_mem (T.open_source.mem_nhds hzT)
      (T.continuousAt hzT (mem_interior_iff_mem_nhds.mp ha'))
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn
  refine ⟨_,Metric.closedBall_mem_nhds _ hr,isCompact_closedBall _ _,
    h a _ (isCompact_closedBall _ _) (fun w hw => (hr' hw).1) ?_⟩
  rintro _ ⟨w,hw,rfl⟩
  exact (hr' hw).2

theorem overlap_jac_ne (i k : ι) (z : ℂ) (hz : z ∈ (overlap j i k).source) :
    deriv (overlap j i k) z ≠ 0 := by
  let T := overlap j i k
  have he : (T.symm ∘ T) =ᶠ[𝓝 z] id := by
    filter_upwards [T.open_source.eventually_mem hz] with w hw
    exact T.left_inv hw
  have hd : HasDerivAt T.symm (deriv T.symm (T z)) (T z) :=
    (overlap_diff j k i _ (T.map_source hz)).hasDerivAt
  have h := hd.comp z (overlap_diff j i k z hz).hasDerivAt
  have e : deriv T.symm (T z) * deriv T z = 1 := h.unique ((hasDerivAt_id' z).congr_of_eventuallyEq he)
  exact right_ne_zero_of_mul (e.trans_ne one_ne_zero)

include hc hw in
theorem beltrami_on_cover (m : ℕ → BeltramiRep j) (μ : BeltramiRep j)
    (h : ∀ a, Vanishing (W a) (fun n => (m n).v (i a) - μ.v (i a)))
    (k : ι) (K : Set ℂ) (hK : IsCompact K) (hk : K ⊆ (j.e k).target) :
    Vanishing K (fun n => (m n).v k - μ.v k) := by
  apply vanishing_on_cover i W hc hK hk
  intro a D hD hT hW
  let T := overlap j k (i a)
  let c := fun z => star (deriv T z) / deriv T z
  have hv : ContinuousOn (deriv T) D := fun z hz =>
    (overlap_analytic j k (i a) z (hT hz)).deriv.continuousAt.continuousWithinAt
  have hc' : ContinuousOn c D := hv.star.div hv (fun z hz => overlap_jac_ne _ _ z (hT hz))
  have hd : ∀ w ∈ T.target, ContDiffAt ℝ 1 T.symm w :=
    fun w hw' => overlap_smooth j (i a) k w hw'
  apply (Vanishing.transport T hD hT hd hc' ((h a).mono (hw a) hW)).congr hD
  intro n z hz
  have he (ν : BeltramiRep j) : deriv T z * ν.v k z = star (deriv T z) * ν.v (i a) (T z) := by
    have hν := ν.law k (i a) ((j.e k).symm z) ((j.e k).map_target (hT hz).1) (hT hz).2
    rw [jac_eq_transition_deriv _ _ _ _ ((j.e k).map_target (hT hz).1) (hT hz).2,
      (j.e k).right_inv (hT hz).1] at hν
    exact hν
  simp only [Pi.sub_apply,c]
  rw [← mul_div_assoc,div_eq_iff (overlap_jac_ne _ _ z (hT hz)),mul_comm _ (deriv T z),
    mul_sub,he,he,mul_comm _ (star _),mul_sub]

include hc hw in
theorem form_on_cover {r : ℂ → ℂ} (hr : Continuous r)
    (s : ℕ → forms J r) (v : forms J r)
    (h : ∀ a (l : L →ₗ[ℂ] ℂ), Vanishing (W a)
      (fun n z => l ((s n).val (i a) z - v.val (i a) z)))
    (k : ι) (K : Set ℂ) (hK : IsCompact K) (hk : K ⊆ (j.e k).target)
    (l : L →ₗ[ℂ] ℂ) :
    Vanishing K (fun n z => l ((s n).val k z - v.val k z)) := by
  apply vanishing_on_cover i W hc hK hk
  intro a D hD hT hW
  let T := overlap j k (i a)
  let e := Module.finBasis ℂ L
  let G := fun z => J.g k (i a) ((j.e k).symm z)
  let c := fun b z => r (deriv T z) * l (G z (e b))
  have hc' (b) : ContinuousOn (c b) D := by
    intro z hz
    have h₁ := J.hol k (i a) ((j.e k).symm z) ((j.e k).map_target (hT hz).1)
      (hT hz).2 (e b) l
    rw [(j.e k).right_inv (hT hz).1] at h₁
    have h₂ := (overlap_analytic j k (i a) z (hT hz)).deriv.continuousAt
    exact ((hr.continuousAt.comp h₂).mul h₁.continuousAt).continuousWithinAt
  have hd : ∀ w ∈ T.target, ContDiffAt ℝ 1 T.symm w :=
    fun w hw' => overlap_smooth j (i a) k w hw'
  have hv := Vanishing.sum hD (fun b => Vanishing.transport T hD hT hd (hc' b)
    ((h a (e.coord b)).mono (hw a) hW))
  apply hv.congr hD
  intro n z hz
  let u := (s n).val (i a) (T z) - v.val (i a) (T z)
  have he : (s n).val k z - v.val k z = r (deriv T z) • G z u := by
    have hh := (s n - v).property.2.2 k (i a) ((j.e k).symm z)
      ((j.e k).map_target (hT hz).1) (hT hz).2
    rw [jac_eq_transition_deriv _ _ _ _ ((j.e k).map_target (hT hz).1) (hT hz).2,
      (j.e k).right_inv (hT hz).1] at hh
    exact hh
  rw [he]
  conv_rhs => rw [← e.sum_repr u]
  simp only [map_smul,map_sum,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  exact mul_left_comm _ _ _

end ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
end
