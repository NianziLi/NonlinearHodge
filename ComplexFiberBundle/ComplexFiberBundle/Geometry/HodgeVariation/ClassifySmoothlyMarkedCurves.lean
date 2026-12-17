import ComplexFiberBundle.Geometry.HodgeVariation.ClassifyProjectiveCurves
import ComplexFiberBundle.Geometry.HodgeVariation.UniformMarkedClassification

noncomputable section
open Filter Topology Set
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.Projective
open SurfaceMarking SurfaceMarking.MarkedClassification SurfaceMarking.MarkedAtlas
open SurfaceMarking.MarkedGluing SurfaceMarking.MarkedPoints SurfaceMarking.MarkedSeparation
open ProductComparison
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

universe u v w

variable {S : Type v} [TopologicalSpace S] [ChartedSpace SurfaceMarking.Plane S]
  {B : Type w} [TopologicalSpace B] {Y : Type u} [TopologicalSpace Y]
  {p : Y → B} (A : SmoothProjectiveCurves p) (hn : ∀ t, Nonempty (CurveFiber p t))
  (o : SurfaceOrientation S) (m : ∀ b, S ≃ₜ CurveFiber p b)

include m in
omit [TopologicalSpace B] [ChartedSpace SurfaceMarking.Plane S] in
theorem nonempty_of_marking {g : ℕ} (hg : HasGenus S g) : ∀ b, Nonempty (CurveFiber p b) :=
  fun b => (show Nonempty S from hg.1.toNonempty).map (m b)

section
variable (L : Type) [NormedAddCommGroup L] [NormedSpace ℂ L]
    [TopologicalSpace (TotalSpace.{u,v} o)] [ChartedSpace L (TotalSpace.{u,v} o)]

/-- A marked comparison is determined on every fiber, and therefore also
on the global pullback over a base of varying dimension. -/
theorem marked_comparison_unique (φ : B → ↥(smoothClasses.{u,v} o))
    (e e' : Y ≃ₜ Pullback (base o) φ)
    (h : Strata.OnStrata A (base o) (MarkedIsoOnStratum A hn o m L) φ e)
    (h' : Strata.OnStrata A (base o) (MarkedIsoOnStratum A hn o m L) φ e') :
    e = e' := by
  apply Homeomorph.ext
  intro y
  let d := A.baseDimension (p y)
  let x : ↥(p ⁻¹' stratum A d) := ⟨y,rfl⟩
  obtain ⟨l,hl,he⟩ := h d
  obtain ⟨l',hl',he'⟩ := h' d
  have eq := markedIsoOnStratum_unique A hn o m L d _ l l' hl hl'
  rw [eq] at he
  exact (he x).trans (he' x).symm
end

/-- Teichmüller classification of smoothly marked projective curve
families. The target is fixed before the family is given. The classifying
map is unique among all maps admitting a marked holomorphic isomorphism.
The isomorphism itself is also unique by marked comparison rigidity. -/
theorem classifySmoothlyMarkedCurves (o : SurfaceOrientation S)
    [CompactSpace S] [T2Space S] {g : ℕ} (hg : HasGenus S g) (h2 : 2 ≤ g) :
  let V := Fin (3*g-3) → ℂ
  let L := V × ℂ
  ∃ (_tb : TopologicalSpace ↥(smoothClasses.{u,v} o))
    (_cb : ChartedSpace V ↥(smoothClasses.{u,v} o))
    (_tt : TopologicalSpace (TotalSpace.{u,v} o))
    (_ct : ChartedSpace L (TotalSpace.{u,v} o)),
    T2Space ↥(smoothClasses.{u,v} o) ∧ IsManifold 𝓘(ℂ,V) 1 ↥(smoothClasses.{u,v} o) ∧
    T2Space (TotalSpace.{u,v} o) ∧ IsManifold 𝓘(ℂ,L) 1 (TotalSpace.{u,v} o) ∧
    ContMDiff 𝓘(ℂ,L) 𝓘(ℂ,V) 1 (base.{u,v} o) ∧
    ∀ (B : Type w) [TopologicalSpace B] (Y : Type u) [TopologicalSpace Y] [T2Space Y]
      (p : Y → B) (A : SmoothProjectiveCurves p) (m : ∀ b, S ≃ₜ CurveFiber p b)
      (ρ : Y → S), (∀ b s, ρ (m b s).val = s) →
      let hn := nonempty_of_marking m hg
      (∀ d, SmoothOrientedOn A hn o m ρ d) →
      ∃! φ : B → ↥(smoothClasses.{u,v} o), Continuous φ ∧
        (∀ d, HolomorphicOnStratum A hn o V d (fun b => φ b.val)) ∧
        ∃ e : Y ≃ₜ Pullback (base o) φ, (∀ y, (e y).val.1 = p y) ∧
          Strata.OnStrata A (base o) (MarkedIsoOnStratum A hn o m L) φ e := by
  have h : ClassifiesProjectiveCurves.{u,v,w} o g :=
    classify_by_strata o (classify_projective_of_regular (classify_regular_trials o hg h2))
  obtain ⟨tb,cb,tt,ct,htb,hmb,htt,hmt,hp,H⟩ := h
  refine ⟨tb,cb,tt,ct,htb,hmb,htt,hmt,hp,?_⟩
  intro B _ Y _ _ p A m ρ inverse hn smooth
  let V := Fin (3*g-3) → ℂ
  let L := V × ℂ
  obtain ⟨φ,⟨hol,iso⟩,uniq⟩ := H B Y p A hn m ρ inverse smooth
  obtain ⟨e,he⟩ := iso.exists
  refine ⟨φ,⟨continuous_classifying_map A hn o V φ hol,hol,e,
    comparison_over_base A hn o m L φ e he,he⟩,?_⟩
  rintro ψ ⟨_,hol',k,_,hk⟩
  exact uniq ψ ⟨hol',k,hk,fun k' hk' => marked_comparison_unique A hn o m L ψ k' k hk' hk⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.Projective
