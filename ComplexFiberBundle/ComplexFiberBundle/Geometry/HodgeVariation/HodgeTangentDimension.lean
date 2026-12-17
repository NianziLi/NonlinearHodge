import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonFiber

/-! Tangent dimensions in Lemma 6.31. We use the facts about the
smooth loci stated immediately before the lemma in line 2840. The
Dolbeault projection is a holomorphic fibration and on the *single*
curve at s there is the usual real analytic comparison. We need only
differentiability within each fixed fiber in both directions. No
continuity, let alone differentiability, of a family of comparisons
is involved. -/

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


variable [T2Space G] [ConnectedSpace G] (hsemi : SemisimpleGroup G)
    (sections : HolomorphicSections A (relPlots J K k genus A)
      (basePoint (A := A) J K k genus))
    (s : S)
    (h : {z : Marked.Total J (curves A genus) K k // z.2.1 = s} ≃
      FiberSpace L (curveCoordinates A) s)
    (hr : FixedRegular (basePoint (A := A) J K k genus) (relPlots J K k genus A) s h)

include hsemi sections hr in
/-- Any matching pair of quotient charts computes the same dimension
relations. The actual vertical spaces are identified by differentiating
the comparison along the two fixed fibers. -/
theorem dimensions_in_charts
    (C : GeometricChart (relPlots J K k genus A))
    (B : QuotientChart L (curveCoordinates A)) (x : C.D.Pts) (y : B.D.Pts)
    (hx : (C.c x).2.1 = s) (he : (h ⟨C.c x,hx⟩).val = chartPoint B y) :
    let p := basePoint (A := A) J K k genus
    let P := (fderiv ℝ (dolProjection p C s A) x.val).toLinearMap.ker
    (∀ v, v ∈ P ↔ Speed (dolSlice p C s) x.val v) ∧
    ∃ T : Submodule ℝ (Coord B.D.dim), (∀ w, w ∈ T ↔ FiberVelocity B s y w) ∧
      Nonempty (P ≃ₗ[ℝ] T) ∧
      Module.finrank ℝ (Coord C.D.dim) =
        Module.finrank ℝ (Coord (A.baseDimension s)) + Module.finrank ℝ T ∧
      Module.finrank ℝ (Coord (A.baseDimension s)) + Module.finrank ℝ T =
        Module.finrank ℝ (Coord B.D.dim) := by
  intro p P
  have hs := coordinate_section A p sections (rel_stable J K k genus A) C x
  have hx' : p (C.c x) = s := hx
  rw [hx'] at hs
  obtain ⟨hp,hd⟩ := dol_speeds p C x s A hx' (dol_projection J K k genus C) hs
  have hy : (B.c y).1 = s := by
    change (chartPoint B y).val.1 = s
    rw [← he]
    exact (h ⟨C.c x,hx⟩).property
  obtain ⟨T,hT,_,he'⟩ := deRhamTangentDimension genus hsemi B y hy
  obtain ⟨e⟩ := fixed_tangents p _ s h hr C B x y hx' he hp hT
  exact ⟨hp,T,hT,⟨e⟩,hd.trans (congrArg (_ + ·) e.finrank_eq),he'.symm⟩

include hsemi sections hr in
/-- The tangent dimension at every point x in the fixed Dolbeault fiber, in the
geometric quotient structures of the actual curve family. -/
theorem hodgeTangentDimension
    (smooth : ∀ z, ∃ C : GeometricChart (relPlots J K k genus A), z ∈ range C.c)
    (z : {z : Marked.Total J (curves A genus) K k // z.2.1 = s}) :
    ∃ (C : GeometricChart (relPlots J K k genus A)) (x : C.D.Pts)
      (B : QuotientChart L (curveCoordinates A)) (y : B.D.Pts),
      C.c x = z.val ∧ B.c y = (h z).val.val ∧
      ∃ T : Submodule ℝ (Coord B.D.dim), (∀ w, w ∈ T ↔ FiberVelocity B s y w) ∧
        Module.finrank ℝ (Coord C.D.dim) =
          Module.finrank ℝ (Coord (A.baseDimension s)) + Module.finrank ℝ T ∧
        Module.finrank ℝ (Coord (A.baseDimension s)) + Module.finrank ℝ T =
          Module.finrank ℝ (Coord B.D.dim) := by
  obtain ⟨C,x,hx⟩ := smooth z.val
  obtain ⟨B,y,hy⟩ := (h z).val.property
  have hπ : (C.c x).2.1 = s := by rw [hx];exact z.property
  have e : (h ⟨C.c x,hπ⟩).val = chartPoint B y := by
    rw [show (⟨C.c x,hπ⟩ : {z : Marked.Total J (curves A genus) K k // z.2.1 = s}) =
      z from Subtype.ext hx]
    exact Subtype.ext hy.symm
  obtain ⟨_,T,hT,_,hd,he⟩ :=
    dimensions_in_charts J K k genus hsemi sections s h hr C B x y hπ e
  exact ⟨C,x,B,y,hx,hy,T,hT,hd,he⟩


end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
