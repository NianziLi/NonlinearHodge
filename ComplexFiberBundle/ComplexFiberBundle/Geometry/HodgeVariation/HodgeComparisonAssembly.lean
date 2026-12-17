import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonProduct
import ComplexFiberBundle.Geometry.HodgeVariation.CommonCurveCoordinates

/-! Assembly for Lemma 6.31. The two quotients are the ones built
from the projective curve coordinates. This reduction does not prove
existence of the fixed-fiber Hodge equivalence, nor the forward
analyticity theorem cited in the paper. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

namespace Comparison

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D}

open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

variable {E Z ι η Δ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {V : Δ → S → Type*} [∀ a s, TopologicalSpace (V a s)]
    (J : ∀ a s, Atlas (V a s) E (CurveFiber f s) G ι)
    (K : Charts G Z η) (k : η)
    (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g)

abbrev curves (A : SmoothProjectiveCurves f)
    (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g) :=
  Common.chart (curveCoordinates A) (Common.fiber_nonempty genus)

abbrev relPlots (A : SmoothProjectiveCurves f) :=
  Marked.totalPlots J (curves A genus) K k (Common.base A)

def dolSigma : (Marked.Total J (curves A genus) K k) ≃
    Σ s, (Marked.AtBase J (curves A genus) K k) s where
  toFun z := ⟨z.2.1,z.1,z.2.2⟩
  invFun z := Marked.insert J (curves A genus) K k z.1 z.2
  left_inv _ := rfl
  right_inv _ := rfl

def flatSigma : (DifferentialModuli.SmoothPart L (curveCoordinates A)) ≃
    Σ s, (FiberSpace L (curveCoordinates A)) s where
  toFun z := ⟨z.val.1,z,rfl⟩
  invFun z := z.2.val
  left_inv _ := rfl
  right_inv := by
    rintro ⟨s,y,hy⟩
    subst s
    rfl

variable (h : ∀ s, (Marked.AtBase J (curves A genus) K k) s ≃ (FiberSpace L (curveCoordinates A)) s)

def total (h : ∀ s, (Marked.AtBase J (curves A genus) K k) s ≃ (FiberSpace L (curveCoordinates A)) s) :
    (Marked.Total J (curves A genus) K k) ≃ (DifferentialModuli.SmoothPart L (curveCoordinates A)) :=
  (dolSigma (A := A) J K k genus).trans ((Equiv.sigmaCongrRight h).trans (flatSigma (A := A) (L := L)).symm)

theorem total_over (z : (Marked.Total J (curves A genus) K k)) :
    ((total J K k genus h) z).val.1 = z.2.1 :=
  (h z.2.1 ⟨z.1,z.2.2⟩).property

theorem total_at (s : S) (z : (Marked.AtBase J (curves A genus) K k) s) :
    total J K k genus h (Marked.insert J (curves A genus) K k s z) = (h s z).val := rfl

theorem inverse_at (s : S) (y : (FiberSpace L (curveCoordinates A)) s) :
    (total J K k genus h).symm y.val = Marked.insert J (curves A genus) K k s ((h s).symm y) := by
  apply (total J K k genus h).injective
  rw [Equiv.apply_symm_apply,total_at,Equiv.apply_symm_apply]

def basePoint (z : (Marked.Total J (curves A genus) K k)) : S := z.2.1

variable [T2Space G] [ConnectedSpace G]
    (hsemi : SemisimpleGroup G)
    (hsec : Sections (A := A) (relPlots J K k genus A)
      (basePoint (A := A) J K k genus))
    (hf : Forward (total J K k genus h) (relPlots J K k genus A))
    (hr : WithinFiber (total J K k genus h) (relPlots J K k genus A))
    (hD : ∀ z, ∃ C : GeometricChart (relPlots J K k genus A), z ∈ range C.c)

include hsemi hsec hf hr in
/-- Dimension and Jacobian in any pair of matching charts for the
classifying families of the given curve. -/
theorem chart_dimensions (C : GeometricChart (relPlots J K k genus A))
    (B : QuotientChart L (curveCoordinates A)) (x : C.D.Pts) (y : B.D.Pts)
    (he : total J K k genus h (C.c x) = chartPoint B y) :
    let s := (C.c x).2.1
    (∃ T : Submodule ℝ (Coord B.D.dim), (∀ w, w ∈ T ↔ FiberVelocity B s y w) ∧
      Module.finrank ℝ (Coord C.D.dim) =
        Module.finrank ℝ (Coord (A.baseDimension s)) + Module.finrank ℝ T ∧
      Module.finrank ℝ (Coord (A.baseDimension s)) + Module.finrank ℝ T =
        Module.finrank ℝ (Coord B.D.dim)) ∧
    ∃ F : Coord C.D.dim → Coord B.D.dim, F x.val = y.val ∧
      Presents (total J K k genus h) C B x F ∧
      Function.Bijective (fderiv ℝ F x.val) := by
  obtain ⟨F,hc,hF,hE⟩ := hf C B x y he
  obtain ⟨r,hd,hi⟩ := fixed_of_within _ hr C B x y he
  have hy : (B.c y).1 = (C.c x).2.1 := by
    rw [← total_over J K k genus h (C.c x),he]
    rfl
  rw [hy] at hi
  have ht := local_comparison (total J K k genus h) C B x y genus hsemi
    (basePoint (A := A) J K k genus) (total_over J K k genus h) hy hc (hsec C x) hF hd hE hi
  exact ⟨ht.2.1,F,hc,hE,ht.1⟩

include hsemi hsec hf hr hD in
/-- The canonical map, inverse and the two analytic structures are
fixed independently. The only inverse regularity used as input is on
individual fibers of the curve family. -/
theorem assembled :
    let := familyTopology (relPlots J K k genus A)
    ∃ g : (Marked.Total J (curves A genus) K k) ≃ₜ
      (DifferentialModuli.SmoothPart L (curveCoordinates A)),
      (∀ z, (g z).val.1 = z.2.1) ∧
      (∀ (s : S) (z : (Marked.AtBase J (curves A genus) K k) s),
        g (Marked.insert J (curves A genus) K k s z) = (h s z).val) ∧
      (∀ (s : S) (y : (FiberSpace L (curveCoordinates A)) s),
        g.symm y.val = Marked.insert J (curves A genus) K k s ((h s).symm y)) ∧
      Forward g.toEquiv (relPlots J K k genus A) ∧ Backward g.toEquiv (relPlots J K k genus A) := by
  let := familyTopology (relPlots J K k genus A)
  obtain ⟨g,hg⟩ := homeomorphism (total J K k genus h) (relPlots J K k genus A)
      (basePoint (A := A) J K k genus)
      genus hsemi (total_over J K k genus h) hsec hf (fixed_of_within _ hr) hD
  refine ⟨g,?_,?_,?_,hg.symm ▸ hf,?_⟩
  · change ∀ z, (g.toEquiv z).val.1 = z.2.1
    rw [hg]
    exact total_over J K k genus h
  · intro s z
    change g.toEquiv _ = _
    rw [hg]
    exact total_at J K k genus h s z
  · intro s y
    change g.toEquiv.symm _ = _
    rw [hg]
    exact inverse_at J K k genus h s y
  · rw [hg]
    exact backward (total J K k genus h) (relPlots J K k genus A)
      (basePoint (A := A) J K k genus)
      genus hsemi (total_over J K k genus h) hsec hf (fixed_of_within _ hr)

include hsemi hsec hf hr hD in
theorem normalized_dol (s : S) :
    let := familyTopology (relPlots J K k genus A)
    ∃ U : Set S, IsOpen U ∧ ∃ hs : s ∈ U,
      ∃ F : {z : (Marked.Total J (curves A genus) K k) // z.2.1 ∈ U} ≃ₜ (↥U × (FiberSpace L (curveCoordinates A)) s),
        (∀ z, (F z).1.val = z.val.2.1) ∧
        ∀ (z : (Marked.AtBase J (curves A genus) K k) s),
          F ⟨Marked.insert J (curves A genus) K k s z,hs⟩ = (⟨s,hs⟩,h s z) := by
  let := familyTopology (relPlots J K k genus A)
  obtain ⟨g,hg⟩ := homeomorphism (total J K k genus h) (relPlots J K k genus A)
      (basePoint (A := A) J K k genus)
      genus hsemi (total_over J K k genus h) hsec hf (fixed_of_within _ hr) hD
  obtain ⟨U,hU,hs,F,hF,hfix⟩ :=
    normalized (total J K k genus h)
      (basePoint (A := A) J K k genus)
      genus hsemi (total_over J K k genus h) g hg s
  exact ⟨U,hU,hs,F,hF,fun z => hfix (Marked.insert J (curves A genus) K k s z) rfl⟩

end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
