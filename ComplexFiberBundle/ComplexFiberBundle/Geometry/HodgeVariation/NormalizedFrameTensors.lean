import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalFrameOverlap
import ComplexFiberBundle.Geometry.HodgeVariation.FixedFrameTensors

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open BundleTypes

variable {P E S G ι κ η Z F : Type*}
    [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A : Atlas P E S G ι}
    {H : Charts G Z η} {e : η} {u : FixedTensor ι E Z}
    {κ₀ : Type*} {D : Charts S (Fin 2 → ℝ) κ₀}
    {j : CurveAtlas S κ} [IsTopologicalGroup G]

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6


namespace FrameAtlas

variable {E' α : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {B : Atlas P E' S G α}

/-- The differential of the identity in the two coordinate systems
intertwines the two descriptions of the given tensors. -/
def Carries (A : Atlas P E S G ι) (B : Atlas P E' S G α)
    (u : FixedTensor ι E Z) (w : FixedTensor α E' Z) : Prop :=
  ∀ p i a, p ∈ (A.c i).source → p ∈ (B.c a).source →
    let T := fderiv ℝ ((B.c a) ∘ (A.c i).symm) (A.c i p)
    ∀ y, T (u.J i (A.c i p) y) = w.J a (B.c a p) (T y) ∧
      w.Φ a (B.c a p) (T y) = u.Φ i (A.c i p) y

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem reverseDerivative (h : Compatible A B.c) (i : ι) (a : α)
    {y : E'} (hy : y ∈ (B.c a).target) (hi : (B.c a).symm y ∈ (A.c i).source) :
    let p := (B.c a).symm y
    let T := fderiv ℝ ((B.c a) ∘ (A.c i).symm) (A.c i p)
    let R := fderiv ℝ ((A.c i) ∘ (B.c a).symm) y
    ∀ t, T (R t) = t := by
  intro p T R t
  have ha := (back h a i hy hi).differentiableAt (by simp)
  have hb := (h.forward a i p hi ((B.c a).map_target hy)).differentiableAt (by simp)
  have he : ((B.c a) ∘ (A.c i).symm) ∘ ((A.c i) ∘ (B.c a).symm) =ᶠ[𝓝 y] id := by
    filter_upwards [((B.c a).symm.continuousAt hy).eventually
      ((A.c i).open_source.eventually_mem hi),(B.c a).open_target.eventually_mem hy] with w hw hw'
    simp only [Function.comp_apply,(A.c i).left_inv hw,(B.c a).right_inv hw',id_eq]
  exact DFunLike.congr_fun
    ((hb.hasFDerivAt.comp (f := (A.c i) ∘ (B.c a).symm) y ha.hasFDerivAt).unique
      ((hasFDerivAt_id _).congr_of_eventuallyEq he)) t

end FrameAtlas


namespace Marked.FramedAtlas
variable (U : FramedAtlas A j H u) (pr : Principal A D H)

open FramedJet
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

variable (h : FrameAtlas.Compatible A (U.chartFamily pr))
    [FiniteDimensional ℂ Z] (hc : ComplexSemisimple H e)

open ProductChart

variable (hu : fixedPair A H e F u) {w : FixedTensor (κ × η × G) (ℂ × Z) Z}
    (hw : FrameAtlas.Carries A (U.frameAtlas pr h) u w)

omit [FiniteDimensional ℂ Z] in
include hc hu hw in
theorem unit_tensors (i : κ) (y : ℂ × Z) (hy : y ∈ (j.e i).target ×ˢ (H.c e).target)
    (t : ℂ × Z) :
    w.J (i,e,1) y t = Complex.I • t ∧
    w.Φ (i,e,1) y t = t.1 • adjointAt H e ((H.c e).symm y.2)⁻¹ (U.φ i y.1) := by
  let B := U.frameAtlas pr h
  let a := (i,e,(1 : G))
  let g := (H.c e).symm y.2
  let p := A.R g (U.σ i y.1)
  have hp : (B.c a).symm y = p := U.unit_inverse pr h i e y
  have hb : y ∈ (B.c a).target := hy
  have ha : p ∈ (B.c a).source := hp ▸ (B.c a).map_target hb
  have he : B.c a p = y := hp ▸ (B.c a).right_inv hb
  obtain ⟨l,hl⟩ := A.cover p
  have he' := frameMap_tensors pr hc hu (U.frame i y.1 hy.1)
    ((H.c e).map_target hy.2) hl
  have hd : (y.1,H.c e ((H.c e).symm y.2)) = y := Prod.ext rfl ((H.c e).right_inv hy.2)
  dsimp only at he'
  rw [hd] at he'
  let T := fderiv ℝ ((B.c a) ∘ (A.c l).symm) (A.c l p)
  let R := fderiv ℝ (frameMap A H l e (U.σ i)) y
  have hs : (A.c l) ∘ (B.c a).symm = frameMap A H l e (U.σ i) := by
    funext x
    exact congrArg (A.c l) (U.unit_inverse pr h i e x)
  have hi : ∀ t, T (R t) = t := by
    have hh := FrameAtlas.reverseDerivative (B := B) h l a hb (by rwa [hp])
    dsimp only at hh
    rw [hp,hs] at hh
    exact hh
  have f₁ : T (u.J l (A.c l p) (R t)) = w.J a (B.c a p) (T (R t)) :=
    (hw p l a hl ha (R t)).1
  have f₂ : w.Φ a (B.c a p) (T (R t)) = u.Φ l (A.c l p) (R t) :=
    (hw p l a hl ha (R t)).2
  rw [he,hi] at f₁ f₂
  exact ⟨f₁.symm.trans ((congrArg T (he'.2 t).1.symm).trans (hi _)),
    f₂.trans (he'.2 t).2⟩

include hw in
theorem normal :
    letI := hc.chartRing
    letI := hc.chartAlgebra
    ∀ r : CompactReduction (U.asAdjoint pr hc),
      (U.jetCoordinates pr h hc).Normal ⟨U.asHiggs pr hc hu,r⟩ w := by
  let _ := hc.chartRing
  let _ := hc.chartAlgebra
  intro r
  let P₀ : HiggsData (U.asAdjoint pr hc) := ⟨U.asHiggs pr hc hu,r⟩
  have eq (i : κ) (z : ℂ) (hz : z ∈ (j.e i).target) :
      fullHiggs P₀ i z = U.φ i z := by
    change (2 * Complex.I) • ((1 / (2 * Complex.I)) • U.table i z) = _
    rw [one_div,smul_inv_smul₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero),U.table_eq hz]
  have op (i : κ) (z : ℂ) (hz : z ∈ (j.e i).target) :
      ∀ᶠ y in 𝓝 (axis H e z), y ∈ (j.e i).target ×ˢ (H.c e).target :=
    ((j.e i).open_target.prod (H.c e).open_target).eventually_mem
      ⟨hz,(H.c e).map_source hc.identityChart⟩
  constructor
  · intro i z hz
    filter_upwards [op i z hz] with y hy
    exact fun t => (U.unit_tensors pr h hc hu hw i y hy t).1
  · intro i z hz
    filter_upwards [op i z hz] with y hy
    intro t
    change w.Φ (i,e,1) y t = t.1 • adjointAt H e ((H.c e).symm y.2)⁻¹ (fullHiggs P₀ i y.1)
    rw [eq i y.1 hy.1]
    exact (U.unit_tensors pr h hc hu hw i y hy t).2
  · intro i z hz
    apply (U.hol i z hz).congr_of_eventuallyEq
    filter_upwards [(j.e i).open_target.eventually_mem hz] with y hy
    exact eq i y hy

end Marked.FramedAtlas

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
