import ComplexFiberBundle.Geometry.HodgeVariation.OppositeBaseHarmonicAverage
import ComplexFiberBundle.Geometry.HodgeVariation.LocalizedHiggsJet
import ComplexFiberBundle.Geometry.HodgeVariation.PullbackStructureJets

noncomputable section
open LieAlgebra
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
namespace ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {j : CurveAtlas X ι}
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {J : AdjointFrames j L} {P : HiggsData J}
    {i : ι} {z : ℂ} {m n : BeltramiRep j} {W : ℂ → ℂ} {r p q : L}

/-- Extract the two Wirtinger derivatives from the real velocity law.
Testing by linear forms uses the same Lie algebra as the frame equations
without making a separate choice of norm on it. -/
theorem pullsHiggs_of_velocity
    (hd : ∀ l : L →ₗ[ℂ] ℂ, DifferentiableAt ℝ (fun u => l (W u • fullHiggs P i u)) z)
    (h : ∀ (l : L →ₗ[ℂ] ℂ) (a : ℂ),
      l ((a • p + (star a) • beltramiHiggs P m i z) -
        (a • q + (star a) • beltramiHiggs P n i z)) =
        fderiv ℝ (fun u => l (W u • fullHiggs P i u)) z a +
          l (a • ⁅fullHiggs P i z,r⁆)) :
    PullsHiggs P i z m n W r p q := by
  let y := beltramiHiggs P m i z
  let y' := beltramiHiggs P n i z
  let b := p - q - ⁅fullHiggs P i z,r⁆
  let f := fun (l : L →ₗ[ℂ] ℂ) (u : ℂ) => l (W u • fullHiggs P i u)
  have hv (l : L →ₗ[ℂ] ℂ) (a : ℂ) :
      fderiv ℝ (f l) z a = a * l b + star a * l (y - y') := by
    unfold f
    rw [eq_sub_of_add_eq (h l a).symm]
    simp only [b,y,y',map_sub,map_add,map_smul,smul_eq_mul]
    ring
  have hi : star Complex.I = - Complex.I := Complex.conj_I
  refine ⟨y,y',y - y',b,(type_variation_iff P m i z _).mpr rfl,
    (type_variation_iff P n i z _).mpr rfl,?_,?_,(sub_add_cancel _ _).symm,?_⟩
  · intro l
    refine ⟨fderiv ℝ (f l) z,(hd l).hasFDerivAt,?_⟩
    rw [hv,hv,hi,star_one]
    ring
  · intro l
    have hc := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp
      (f := f l) z (hd l).hasFDerivAt
    refine ⟨_,hc,?_⟩
    change star (fderiv ℝ (f l) z Complex.I) =
      Complex.I * (star (fderiv ℝ (f l) z 1) - 2 * star (l b))
    rw [hv,hv,hi,star_one]
    simp only [star_add,star_mul,star_neg,star_one,hi]
    ring
  · dsimp only [b]
    rw [sub_add_cancel,sub_add_cancel]

end ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
end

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

omit [FiniteDimensional ℂ Z] in
private theorem product_d {W : ℂ → ℂ} {K : ℂ → Z} {z : ℂ} (a : ℂ)
    (hd : DifferentiableAt ℝ W z) (hk : DifferentiableAt ℂ K z) :
    fderiv ℝ (fun u => W u • K u) z a =
      a • fderiv ℝ K z (W z) + fderiv ℝ W z a • K z := by
  have hh := DFunLike.congr_fun (hd.hasFDerivAt.smul
    (hk.restrictScalars ℝ).hasFDerivAt).fderiv a
  change fderiv ℝ (fun u => W u • K u) z a = W z • fderiv ℝ K z a + fderiv ℝ W z a • K z at hh
  rw [hh,hk.fderiv_restrictScalars ℝ]
  change W z • fderiv ℂ K z a + _ = a • fderiv ℂ K z (W z) + _
  rw [← map_smul,← map_smul,smul_eq_mul,smul_eq_mul,mul_comm]

omit [FiniteDimensional ℂ L] in
include hg hn he in
theorem form_velocity (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) (t : ℂ) :
    let k := C.coefficient P i
    let W := (C.projected hg hX).v i
    let ξ := C.origin i z hz
    (v (C.idx i) ξ (t,0)).2 - (w (C.idx i) ξ (t,0)).2 =
      fderiv ℝ (fun u => W u • k u) z t +
      t • tangentBracket H e (k z) (C.field X i z).2 := by
  intro k W ξ
  let y := axis H e z
  have hk : DifferentiableAt ℂ k z := hn.smooth i z hz
  have dW : DifferentiableAt ℝ W z :=
    ((C.projected hg hX).smooth i z hz).differentiableAt (by simp)
  have eq (r : ℂ × Z) : p.Φ (C.idx i) y r = r.1 • k z := by
    have hx := (hn.form i z hz).self_of_nhds r
    simp only [axis,(H.c e).left_inv hg.identityChart,inv_one,hg.adjoint_unit] at hx
    exact hx
  have h := congrArg (fun f : Values A Z => (f (C.idx i) ξ (t,0)).2) he
  change _ = fderiv ℝ (constΦ p (C.idx i)) (0,y) (0,C.field X i z) (t,0) +
    p.Φ (C.idx i) y (fderiv ℝ (X (C.idx i)) y (t,0)) at h
  rw [C.form_derivative hg hn i z hz,eq,← C.field_derivative hX i z hz,
    ← C.projected_derivative hg hX i z hz] at h
  rw [product_d t dW hk]
  rw [smul_add,add_right_comm] at h
  exact h

include hg hn hv hw he in
theorem pull_higgs (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    PullsHiggs P i z a.m b.m ((C.projected hg hX).v i) ((C.term hg hX).val i z)
      (a.p.val i z) (b.p.val i z) := by
  let k := C.coefficient P i
  let W := (C.projected hg hX).v i
  let f := fun u => W u • k u
  have hk : DifferentiableAt ℂ k z := hn.smooth i z hz
  have dW : DifferentiableAt ℝ W z :=
    ((C.projected hg hX).smooth i z hz).differentiableAt (by simp)
  have df : DifferentiableAt ℝ f z := dW.smul (hk.restrictScalars ℝ)
  have hs (ℓ : L →ₗ[ℂ] ℂ) : (fun u => ℓ (W u • fullHiggs P i u)) =
      (C.functional ℓ) ∘ f := by
    funext u
    change _ = ℓ (C.τ (W u • C.τ.symm (fullHiggs P i u)))
    rw [map_smul C.τ,LinearEquiv.apply_symm_apply]
  have hl (ℓ : L →ₗ[ℂ] ℂ) := ((C.functional ℓ).restrictScalars ℝ).hasFDerivAt.comp
    (f := f) z df.hasFDerivAt
  apply pullsHiggs_of_velocity
  · intro ℓ
    rw [hs]
    exact (hl ℓ).differentiableAt
  · intro ℓ t
    have h := C.form_velocity hg hX hn he i z hz t
    have eq : fderiv ℝ ((C.functional ℓ) ∘ f) z t = ℓ (C.τ (fderiv ℝ f z t)) :=
      DFunLike.congr_fun (hl ℓ).fderiv t
    rw [hs,eq,← (hv i z hz).2.2 t,← (hw i z hz).2.2 t,← map_sub C.τ,h,
      map_add C.τ,map_smul C.τ,C.bracket]
    have he' : (C.term hg hX).val i z = C.τ (C.field X i z).2 :=
      C.vertical_eq X i z hz
    rw [he',map_add]
    dsimp only [k,coefficient]
    rw [LinearEquiv.apply_symm_apply]
    rfl

end Coordinates

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
end
