import ComplexFiberBundle.Geometry.HodgeVariation.OppositeBaseHarmonicAverage
import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalFrameField

noncomputable section
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
namespace ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

private theorem scalar_bar_of_velocity {z d : ℂ} {f : ℂ → ℂ}
    (hf : DifferentiableAt ℝ f z)
    (hd : d = Complex.I * fderiv ℝ f z 1 - fderiv ℝ f z Complex.I) :
    ScalarBar f z ((2 * Complex.I)⁻¹ * d) := by
  have hn : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have he : Complex.I * (2 * ((2 * Complex.I)⁻¹ * d)) = d := by
    rw [← mul_assoc,mul_comm Complex.I (2 : ℂ),← mul_assoc,mul_inv_cancel₀ hn,one_mul]
  refine ⟨fderiv ℝ f z,hf.hasFDerivAt,?_⟩
  rw [mul_sub,he,hd,sub_sub_cancel]

private theorem velocity_balance {M : Type*} [AddCommGroup M] {x y s : M}
    (h : x - y = s + s) : x + -s = s + y := by
  rw [← sub_eq_add_neg,sub_eq_iff_eq_add,add_right_comm s y s]
  exact sub_eq_iff_eq_add.mp h

/-- Recover the two Dolbeault velocities from the real differential
equations for the principal complex structure. The vertical equation is
tested by all complex linear functionals on the original Lie algebra. -/
theorem pullsStructure_of_velocity {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {z m n : ℂ} {b c : L} {W : ℂ → ℂ} {r : ℂ → L}
    (hW : DifferentiableAt ℝ W z)
    (hr : ∀ ℓ : L →ₗ[ℂ] ℂ, DifferentiableAt ℝ (fun y => ℓ (r y)) z)
    (h₁ : m - n = Complex.I * fderiv ℝ W z 1 - fderiv ℝ W z Complex.I)
    (h₂ : ∀ ℓ : L →ₗ[ℂ] ℂ, ℓ (b - c) =
      Complex.I * fderiv ℝ (fun y => ℓ (r y)) z 1 - fderiv ℝ (fun y => ℓ (r y)) z Complex.I) :
    ∃ (u : ℂ) (v : L), ScalarBar W z u ∧ DbarAt r z v ∧ PullsStructure m n b c u v := by
  have hn : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  refine ⟨(2 * Complex.I)⁻¹ * (m-n),(2 * Complex.I)⁻¹ • (b-c),
    scalar_bar_of_velocity hW h₁,?_,?_⟩
  · intro ℓ
    rw [map_smul,smul_eq_mul]
    exact scalar_bar_of_velocity (hr ℓ) (h₂ ℓ)
  · rw [PullsStructure,neg_mul,neg_smul]
    constructor
    · apply velocity_balance
      rw [← add_mul,← two_mul,← mul_assoc,mul_inv_cancel₀ hn,one_mul]
    · apply velocity_balance
      rw [← add_smul,← two_mul,smul_smul,mul_inv_cancel₀ hn,one_smul]

end ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

noncomputable section
open Set Filter LieAlgebra
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
open TensorJet

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {Q S Z G ν η ι : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas S ι} {J : AdjointFrames j L} {D : PrincipalJet J}
    {P : HiggsData J} {A : Atlas Q (ℂ × Z) S G ν} {H : Charts G Z η} {e : η}


namespace Coordinates
variable (C : Coordinates A H e D) (hg : ComplexSemisimple H e)
    {X : ν → ℂ × Z → ℂ × Z} (hX : Field A X)
    {p : FixedTensor ν (ℂ × Z) Z} (hn : C.Normal P p)
    {a b : FrameDeformation P D} {v w : Values A Z}
    (hv : C.Reads P v a) (hw : C.Reads P w b)
    (he : v - w = fixedOrbit A p ⟨X,hX⟩)

omit [IsTopologicalGroup G] [FiniteDimensional ℂ Z] [FiniteDimensional ℂ L] in
include hX in
theorem field_derivative (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) (u : ℂ) :
    fderiv ℝ (C.field X i) z u = fderiv ℝ (X (C.idx i)) (axis H e z) (u,0) := by
  have dx := fieldD (⟨X,hX⟩ : fields A) _ (C.origin i z hz)
  have da := (hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const (H.c e 1) z)
  exact DFunLike.congr_fun (dx.hasFDerivAt.comp (f := axis H e) z da).fderiv u

omit [FiniteDimensional ℂ Z] [FiniteDimensional ℂ L] in
include hX in
theorem projected_derivative (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) (u : ℂ) :
    fderiv ℝ ((C.projected hg hX).v i) z u = (fderiv ℝ (C.field X i) z u).1 :=
  DFunLike.congr_fun ((C.field_smooth hX i z hz).differentiableAt (by simp)).hasFDerivAt.fst.fderiv u

omit [FiniteDimensional ℂ L] in
include hX in
theorem vertical_derivative (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target)
    (ℓ : L →ₗ[ℂ] ℂ) (u : ℂ) :
    fderiv ℝ (fun y => ℓ ((C.term hg hX).val i y)) z u =
      ℓ (C.τ (fderiv ℝ (C.field X i) z u).2) := by
  have dx := ((C.field_smooth hX i z hz).differentiableAt (by simp)).hasFDerivAt.snd
  have he : (fun y => ℓ ((C.term hg hX).val i y)) =ᶠ[𝓝 z]
      (C.functional ℓ) ∘ (fun y => (C.field X i y).2) := by
    filter_upwards [(j.e i).open_target.eventually_mem hz] with y hy
    exact congrArg ℓ (C.vertical_eq X i y hy)
  have h := ((C.functional ℓ).restrictScalars ℝ).hasFDerivAt.comp
    (f := fun y => (C.field X i y).2) z dx
  exact DFunLike.congr_fun (h.congr_of_eventuallyEq he).fderiv u

omit [IsTopologicalGroup G] [FiniteDimensional ℂ Z] [FiniteDimensional ℂ L] in
include hn in
theorem J_derivative (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    fderiv ℝ (constJ p (C.idx i)) ((0 : ℂ),axis H e z) = 0 := by
  have he : constJ p (C.idx i) =ᶠ[𝓝 ((0 : ℂ),axis H e z)]
      (fun _ => p.J (C.idx i) (axis H e z)) := by
    have hd : ContinuousAt (fun y : ℂ × ℂ × Z => y.2) (0,axis H e z) := continuousAt_snd
    filter_upwards [hd.eventually (hn.complex i z hz)] with y hy
    apply ContinuousLinearMap.ext
    intro t
    exact (hy t).trans ((hn.complex i z hz).self_of_nhds t).symm
  rw [he.fderiv_eq]
  exact (hasFDerivAt_const _ _).fderiv

omit [IsTopologicalGroup G] [FiniteDimensional ℂ Z] [FiniteDimensional ℂ L] in
include hn hv hw he in
theorem structure_velocity (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    let d := fderiv ℝ (C.field X i) z
    a.m.v i z - b.m.v i z = Complex.I * (d 1).1 - (d Complex.I).1 ∧
    a.B.val i z - b.B.val i z = C.τ (Complex.I • (d 1).2 - (d Complex.I).2) := by
  intro d
  let ξ := C.origin i z hz
  let y := axis H e z
  have hj (r : ℂ × Z) : p.J (C.idx i) y r = Complex.I • r :=
    (hn.complex i z hz).self_of_nhds r
  have hi : (v (C.idx i) ξ (1,0)).1 - (w (C.idx i) ξ (1,0)).1 =
      Complex.I • d 1 - d Complex.I := by
    have h := congrArg (fun f : Values A Z => (f (C.idx i) ξ (1,0)).1) he
    change _ = (-fderiv ℝ (X (C.idx i)) y (p.J (C.idx i) y (1,0)) +
      (fderiv ℝ (constJ p (C.idx i)) (0,y) (0,X (C.idx i) y) (1,0) +
      p.J (C.idx i) y (fderiv ℝ (X (C.idx i)) y (1,0)))) at h
    rw [C.J_derivative hn i z hz,hj,hj,zero_apply,zero_apply,zero_add,add_comm,
      ← sub_eq_add_neg] at h
    have hi' : Complex.I • ((1 : ℂ),(0 : Z)) = (Complex.I,(0 : Z)) := by simp
    rw [hi',← C.field_derivative hX i z hz,← C.field_derivative hX i z hz] at h
    exact h
  rw [← (hv i z hz).1,← (hw i z hz).1,← (hv i z hz).2.1,← (hw i z hz).2.1,← map_sub]
  exact ⟨congrArg Prod.fst hi,congrArg C.τ (congrArg Prod.snd hi)⟩

omit [FiniteDimensional ℂ L] in
include hg hn hv hw he in
theorem pull_structure (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    ∃ (u : ℂ) (r : L), ScalarBar ((C.projected hg hX).v i) z u ∧
      DbarAt ((C.term hg hX).val i) z r ∧
      PullsStructure (a.m.v i z) (b.m.v i z) (a.B.val i z) (b.B.val i z) u r := by
  obtain ⟨h₁,h₂⟩ := C.structure_velocity hX hn hv hw he i z hz
  refine pullsStructure_of_velocity
    (((C.projected hg hX).smooth i z hz).differentiableAt (by simp))
    (fun ℓ => ((C.term hg hX).smooth i z hz ℓ).differentiableAt (by simp)) ?_ ?_
  · rw [C.projected_derivative hg hX i z hz,C.projected_derivative hg hX i z hz]
    exact h₁
  · intro ℓ
    rw [h₂,C.vertical_derivative hg hX i z hz,C.vertical_derivative hg hX i z hz,
      map_sub,map_smul,map_sub,map_smul]
    rfl

end Coordinates

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
end
