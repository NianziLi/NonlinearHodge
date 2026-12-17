import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonOriginalMatch
import ComplexFiberBundle.Geometry.HodgeVariation.HodgeNormalizedDolbeaultChart

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open OrbitDefect OrbitDefect.BundleTypes
universe u v w l

variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    [T2Space G] [ConnectedSpace G]
    (A : SmoothProjectiveCurves f)
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (L : ComplexLieChart e)


open SmoothModel Isom
namespace Relative

variable {A genus L} (ss : SemisimpleGroup G) (R : ∀ s, RadialCoordinates A genus L s)
    {κ : S → Type w} (c : ∀ s, (R s).Base → κ s → OpenPartialHomeomorph (CurveFiber f s) ℂ)




variable (legal : ∀ s, (R s).Compatible (c s))
variable (a : Changes R c) (H : ∀ s, Center ss R s ≃ FiberSpace L (curveCoordinates A) s)
variable {Y : ∀ s, bundleLabels A genus L s ss → Type l}
    (χ : ∀ s (δ : bundleLabels A genus L s ss) b,
      Marked.GoodFiber (ℂ × Coord (LieCharts.ofComplex e L).dim) (rep δ).A (RadialCoordinates.fiberCharts (c s) b)
        (hodgeGroup L) 1 ≃ Y s δ)
    (K : Subgroup G) (σ : Cartan L K)


variable (hh : FixedHodge ss R H K σ)
    (hv : CharacterValues ss R c χ σ.adjoint K)
    (hi : FixedInjective ss R K σ)
    (hs : ∀ s, SmoothInCharts (onOriginal ss R c a H χ s) (actualPlots ss R s))
    (hd : ∀ s z, ∃ C : GeometricChart (actualPlots ss R s), z ∈ range C.c)

include hh hv hi hs hd in
theorem original_glue :
    ∃ m : Identified ss R,
      let _ := naturalTopology ss R m
      ∃ F : Total ss R ≃ₜ DifferentialModuli.SmoothPart L (curveCoordinates A),
        (∀ x, (F x).val.1 = x.1) ∧
        (∀ s x, F ⟨s,x⟩ = (H s x).val) ∧
        (∀ s (y : FiberSpace L (curveCoordinates A) s), F.symm y.val = ⟨s,(H s).symm y⟩) ∧
        ∀ s, let _ := familyTopology (actualPlots ss R s)
          Topology.IsOpenEmbedding (put ss R m s) ∧
          range (put ss R m s) = {x | x.1 ∈ (R s).N.domain} ∧
          ∀ z, F (put ss R m s z) = (onOriginal ss R c a H χ s z).val := by
  let m := descent ss R c a H χ K σ hh hv hi
  let _ := naturalTopology ss R m
  have he := hodge_restrict ss R c a H χ K σ hh hv hi m
  obtain ⟨F,hF,hj⟩ := Gluing.glued (actualPlots ss R)
    (put ss R m) (fun s => (R s).N.domain)
    (onOriginal ss R c a H χ) (hodge ss R H)
    (fun s => (R s).N.isOpen) (fun s => ⟨s,(R s).N.mem⟩) hs hd he
  refine ⟨m,F,?_,?_,?_,?_⟩
  · intro x
    change (F.toEquiv x).val.1 = _
    rw [hF,hodge_over]
  · intro s x
    change F.toEquiv ⟨s,x⟩ = _
    rw [hF,hodge_fiber]
  · intro s y
    change F.toEquiv.symm y.val = _
    rw [hF,hodge_inverse]
  · intro s
    refine ⟨(hj s).1,?_,?_⟩
    · rw [(hj s).2]
      ext x
      exact iff_of_eq (congrArg (fun b => b ∈ (R s).N.domain) (hodge_over ss R H x))
    · intro z
      change F.toEquiv _ = _
      rw [hF,he]




omit [T2Space G] [ConnectedSpace G] in
include legal in
theorem changesOf : Changes R c := fun s => (legal s).change (R s)

/-- The chart maps use equality of actual principal Higgs bundles. -/
theorem put_iff (m : Identified ss R) (s : S) (z : Actual ss R s)
    (x : Center ss R z.2.1.val) :
    (put ss R m s z).2 = x ↔ SameBundle ss R s z x := by
  have hx : SameBundle ss R s z (put ss R m s z).2 :=
    Classical.choose_spec (m s z).exists
  exact ⟨fun e => e ▸ hx,fun h => (m s z).unique hx h⟩

theorem natural_open (m : Identified ss R) (V : Set (Total ss R)) :
    let _ := naturalTopology ss R m
    IsOpen V ↔ ∀ s, PlotOpen ((R s).actualPlots ss) (put ss R m s ⁻¹' V) := Iff.rfl

theorem put_center (m : Identified ss R) (s : S) (x : Center ss R s) :
    put ss R m s x.val = ⟨s,x⟩ := by
  obtain ⟨z,rfl⟩ := (fixedIndex ss R s).symm.surjective x
  let u := (fixedIndex ss R s).symm z
  have hz : SameBundle ss R s u.val u := by
    change Same z.2.val.val (fixedIndex ss R s ((fixedIndex ss R s).symm z)).2.val.val
    rw [Equiv.apply_symm_apply]
    exact (same_eq _ _).mpr rfl
  exact congrArg (fun y : Center ss R s => (⟨s,y⟩ : Total ss R))
    ((m s u.val).unique (Classical.choose_spec (m s u.val).exists) hz)

/-- The geometry of the indicated smooth loci. The two fixed
comparison tests use only the Hodge isomorphisms on single curves.
The foliation acts on each marked universal branch. -/
def Background : Prop :=
  ∀ s, let _ := (R s).top
       BranchFoliations ((R s).bundleAtlas ss) (c s) (hodgeGroup L) 1 (R s).T (χ s) ∧
       RadialCoordinates.Compatible.MarkedFixed (R s) ss (c s) K σ ∧
       HolomorphicSections A ((R s).actualPlots ss) ((R s).projection ss) ∧
       RadialCoordinates.Compatible.FixedHodge (R s) ss K σ ∧
       (∀ z, ∃ D : GeometricChart ((R s).actualPlots ss), z ∈ range D.c)

variable (bg : Background ss R c χ K σ)

include hh hv bg in
theorem smooth_in_original (s : S) :
    SmoothInCharts (onOriginal ss R c (changesOf R c legal) H χ s)
      (actualPlots ss R s) := by
  obtain ⟨hp,ht,hs,hr,hd⟩ := bg s
  have hx : RadialCoordinates.Compatible.AtOrigin (R := R s) ss (H s) K σ := by
    intro δ x
    exact (hh s ⟨⟨δ,⟨s,(R s).N.mem⟩,x⟩,rfl⟩ _).mp rfl
  have hχ : RadialCoordinates.Compatible.CharacterTest (R := R s) (c := c s)
      ss (χ s) K σ := hv s
  have h₁ := (legal s).fixed_regularity ss (χ s) (H s) K σ hx hχ hr
  have h₂ := (legal s).vertical ss (χ s) (H s) K σ hx hχ ht
  obtain ⟨P,_,_,_,_,hP⟩ := (legal s).projective_product ss (χ s) (H s) hp h₂ hs h₁ hd
  exact hP

end Relative
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end


noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open OrbitDefect OrbitDefect.BundleTypes
universe u v w l

variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    [T2Space G] [ConnectedSpace G]
    (A : SmoothProjectiveCurves f)
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (L : ComplexLieChart e)


open SmoothModel Isom
namespace Relative



abbrev chosen (s : S) := (projectivePatch A genus L s).R
abbrev coordinates (s : S) := (projectivePatch A genus L s).c
omit [T2Space G] [ConnectedSpace G] in
theorem compatible (s : S) : (chosen A genus L s).Compatible (coordinates A genus L s) :=
  (projectivePatch A genus L s).legal

/-- The comparison on the full smooth loci of the given projective
family is a homeomorphism over S, with the prescribed pointwise
formula on each fiber in both directions. Every marked open subset
is identified by actual gauge equivalence with its original relative
Higgs quotient in the topology tested by classifying plots. -/
theorem relativeHodgeHomeomorphism (ss : SemisimpleGroup G) :
    let R := chosen A genus L
    let c := coordinates A genus L
    let legal := compatible A genus L
    ∀ (H : ∀ s, Center ss R s ≃ FiberSpace L (curveCoordinates A) s)
      {Y : ∀ s, bundleLabels A genus L s ss → Type l}
      (χ : ∀ s (δ : bundleLabels A genus L s ss) b,
        Marked.GoodFiber (ℂ × Coord (LieCharts.ofComplex e L).dim) (rep δ).A (c s b)
          (hodgeGroup L) 1 ≃ Y s δ)
      (K : Subgroup G) (σ : Cartan L K),
    FixedHodge ss R H K σ →
    FixedInjective ss R K σ →
    CharacterValues ss R c χ σ.adjoint K →
    Background ss R c χ K σ →
    ∃ m : Identified ss R,
      let _ := naturalTopology ss R m
      ∃ F : Total ss R ≃ₜ DifferentialModuli.SmoothPart L (curveCoordinates A),
        (∀ x, (F x).val.1 = x.1) ∧
        (∀ s x, F ⟨s,x⟩ = (H s x).val) ∧
        (∀ s (y : FiberSpace L (curveCoordinates A) s), F.symm y.val = ⟨s,(H s).symm y⟩) ∧
        ∀ s, let _ := familyTopology ((R s).actualPlots ss)
          Topology.IsOpenEmbedding (put ss R m s) ∧
          range (put ss R m s) = {x | x.1 ∈ (R s).N.domain} ∧
          ∀ z, F (put ss R m s z) = ((legal s).originalMap ss (χ s) (H s) z).val := by
  intro R c legal H Y χ K σ hh hi hv bg
  have hs := smooth_in_original ss R c legal H χ K σ hh hv bg
  exact original_glue ss R c (changesOf R c legal) H χ K σ hh hv hi hs
    (fun s => (bg s).2.2.2.2)

end Relative
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
