import NonlinearBKNMorphism.Geometry.Correspondence.MonodromyEquivalence

/-!
# Projective monodromy and geometric flat maps

Work directly with homogeneous embeddings of the original complex
manifolds. An affine chart on each group orbit suffices to test the
equivariance equation against the homogeneous equations of the graph.
We first transfer the arbitrary model spaces to standard coordinates
to apply the projective graph theorem.
-/

noncomputable section
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.FlatBundles
open ComplexFiberBundle.Geometry.FlatBundles.LinearSlice.Chow
open LinearSlice AffineCoordinates Equivariance JointAuxiliary
open scoped Manifold ContDiff Topology
open Filter Set

namespace NonlinearBKNMorphism.ProjectiveMonodromy

universe u
variable {I J : Type} [Fintype I] [Fintype J]

local instance projRealModel (Y : ComplexManifold.{u}) : NormedSpace ℝ Y.model :=
  NormedSpace.restrictScalars ℝ ℂ Y.model
local instance projRealTower (Y : ComplexManifold.{u}) : IsScalarTower ℝ ℂ Y.model :=
  IsScalarTower.restrictScalars ℝ ℂ Y.model

def dim (Y : ComplexManifold.{u}) := Module.finrank ℂ Y.model

def basis (Y : ComplexManifold.{u}) : Y.model ≃L[ℂ] Domain (dim Y) :=
  (Module.finBasis ℂ Y.model).equivFun.toContinuousLinearEquiv

def adapted (Y : ComplexManifold.{u}) (y : Y.carrier) :
    OpenPartialHomeomorph Y.carrier (Domain (dim Y)) :=
  (chartAt Y.model y).transHomeomorph (basis Y).toHomeomorph

@[instance_reducible] def standard (Y : ComplexManifold.{u}) : ChartedSpace (Domain (dim Y)) Y.carrier where
  atlas := range (adapted Y)
  chartAt := adapted Y
  mem_chart_source _ := mem_chart_source _ _
  chart_mem_atlas _ := mem_range_self _


/-- A smooth projective embedding, tested in affine coordinates and
in the given charts. The homogeneous representatives may be discontinuous. -/
structure Coordinates (Y : ComplexManifold.{u}) (I : Type) [Fintype I] where
  lift : Y.carrier → V I
  nonzero : ∀ y, lift y ≠ 0
  separates : ∀ y y' (a : ℂ), lift y = a • lift y' → y = y'
  analytic : ∀ y, ∀ U : V I →L[ℂ] ℂ, U (lift y) ≠ 0 →
    AnalyticAt ℂ (normalizedChartLift Y.model lift U y) (chartAt Y.model y y)
  immersion : ∀ y, ∀ U : V I →L[ℂ] ℂ, U (lift y) ≠ 0 →
    Function.Injective (fderiv ℂ (normalizedChartLift Y.model lift U y) (chartAt Y.model y y))

variable {X Y : ComplexManifold.{u}}

theorem Coordinates.embedding (c : Coordinates Y I) :
    let _ := standard Y
    ProjectiveEmbedding (dim Y) c.lift := by
  let _ := standard Y
  have h₁ (y : Y.carrier) (U : V I →L[ℂ] ℂ) (hu : U (c.lift y) ≠ 0) :
      AnalyticAt ℂ (normalizedChartLift Y.model c.lift U y)
        ((basis Y).symm (adapted Y y y)) := by
    change AnalyticAt ℂ _ ((basis Y).symm ((basis Y) (chartAt Y.model y y)))
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact c.analytic y U hu
  refine ⟨⟨c.nonzero,fun y U hu =>
    (h₁ y U hu).comp ((basis Y).symm.analyticAt _),?_⟩,c.separates⟩
  intro y U hu
  let g := normalizedChartLift Y.model c.lift U y
  change Function.Injective (fderiv ℂ (g ∘ (basis Y).symm) (adapted Y y y))
  rw [fderiv_comp _ (h₁ y U hu).differentiableAt (basis Y).symm.differentiableAt,
    ContinuousLinearEquiv.fderiv]
  have hi : Function.Injective (fderiv ℂ g ((basis Y).symm (adapted Y y y))) := by
    change Function.Injective (fderiv ℂ g ((basis Y).symm ((basis Y) (chartAt Y.model y y))))
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact c.immersion y U hu
  exact hi.comp (basis Y).symm.injective


private theorem local_analytic {f : X.carrier → Y.carrier}
    (h : MDifferentiable 𝓘(ℂ,X.model) 𝓘(ℂ,Y.model) f)
    (x : X.carrier) (y : Y.carrier) (a : X.model)
    (ha : a ∈ (chartAt X.model x).target)
    (hy : f ((chartAt X.model x).symm a) ∈ (chartAt Y.model y).source) :
    AnalyticAt ℂ (chartAt Y.model y ∘ f ∘ (chartAt X.model x).symm) a := by
  let _ := FiniteDimensional.completeSpace ℂ Y.model
  let e := chartAt X.model x
  let d := chartAt Y.model y
  let W := e.target ∩ e.symm ⁻¹' (f ⁻¹' d.source)
  have ho : IsOpen W := e.symm.isOpen_inter_preimage (d.open_source.preimage h.continuous)
  have hg : DifferentiableOn ℂ (d ∘ f ∘ e.symm) W := by
    intro z hz
    have he : MDifferentiableAt 𝓘(ℂ,X.model) 𝓘(ℂ,X.model) e.symm z :=
      (mdifferentiable_chart (I := 𝓘(ℂ,X.model)) x).symm.mdifferentiableAt hz.1
    have hd : MDifferentiableAt 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) d (f (e.symm z)) :=
      (mdifferentiable_chart (I := 𝓘(ℂ,Y.model)) y).mdifferentiableAt hz.2
    exact (mdifferentiableAt_iff_differentiableAt.mp
      (hd.comp z ((h _).comp z he))).differentiableWithinAt
  exact MultiComplexRegularity.differentiableOn_analyticOnNhd ho hg a ⟨ha,hy⟩


private theorem adapted_analytic {f : X.carrier → Y.carrier}
    (h : MDifferentiable 𝓘(ℂ,X.model) 𝓘(ℂ,Y.model) f)
    (x : X.carrier) (y : Y.carrier) (a : Domain (dim X))
    (ha : a ∈ (adapted X x).target)
    (hy : f ((adapted X x).symm a) ∈ (adapted Y y).source) :
    AnalyticAt ℂ (adapted Y y ∘ f ∘ (adapted X x).symm) a := by
  have hu := local_analytic (X := X) (Y := Y) h x y ((basis X).symm a) ha hy
  exact ((basis Y).analyticAt _).comp (hu.comp ((basis X).symm.analyticAt a))

private theorem standard_manifold (Y : ComplexManifold.{u}) :
    let _ := standard Y
    IsManifold 𝓘(ℂ,Domain (dim Y)) 1 Y.carrier := by
  let _ := standard Y
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ a ha
  have h := adapted_analytic (X := Y) (Y := Y) mdifferentiable_id x y a ha.1.1 ha.1.2
  exact h.contDiffAt.contDiffWithinAt

theorem projective_map [CompactSpace X.carrier] (c : Coordinates X I)
    (d : Coordinates Y J) (f : ComplexManifold.HolomorphicMap X Y) :
    ProjectiveCase c.lift d.lift f := by
  let _ := standard X
  let _ := standard Y
  refine ⟨dim X,dim Y,standard X,standard Y,inferInstance,
    standard_manifold X,c.embedding,d.embedding,f.holomorphic.continuous,?_⟩
  intro x
  have hx : x ∈ (adapted X x).source := mem_chart_source _ _
  exact adapted_analytic (X := X) (Y := Y) f.holomorphic x (f x) (adapted X x x)
    ((adapted X x).map_source hx) (by rw [(adapted X x).left_inv hx]; exact mem_chart_source _ _)


variable {K : KahlerBase.{u}} {L M : ReductiveOfKahlerType K}

/-- Regularity is required just for the individual orbit maps. -/
def RegularOrbits (c : Coordinates L.Y I) : Prop :=
  ∀ y : L.Y.carrier, LocalCoordinates L.G.coord
    (fun g => (c.lift (L.act g y)).ofLp)

/-- The joint closure argument on the original monodromy groups.
Neither algebraic schemes representing the fibers nor a choice of a
morphism of such schemes is used. -/
theorem joint [CompactSpace L.Y.carrier] (c : Coordinates L.Y I) (d : Coordinates M.Y J)
    (hc : RegularOrbits (L := L) c) (hd : RegularOrbits (L := M) d)
    (F : FlatMorphism L M) : JointEquivariant F := by
  intro g y
  let C := {p : L.G.Points × M.G.Points | F.ψ (L.act p.1 y) = M.act p.2 (F.ψ y)}
  have hz : zar (pairCoords L.G.coord M.G.coord) C = C :=
    closed_chart (r := fun a => L.act a y) (t := fun b => M.act b (F.ψ y))
      (Or.inr (projective_map c d F.ψ)) (hc y) (hd (F.ψ y))
  change (proj₁ L M g,proj₂ L M g) ∈ C
  rw [← hz]
  intro P hP
  apply g.property P
  rintro _ ⟨γ,rfl⟩
  exact hP (L.ρ γ,M.ρ γ) (F.equivariant γ y)

/-- The entire admissibility equivalence on flat holomorphic maps.
Compactness is needed for the source only. -/
def admissibleEquiv [CompactSpace L.Y.carrier] (c : Coordinates L.Y I) (d : Coordinates M.Y J)
    (hc : RegularOrbits (L := L) c) (hd : RegularOrbits (L := M) d) :
    Admissible.Hom L M ≃ FlatMorphism L M where
  toFun := Subtype.val
  invFun F := ⟨F,admissible (joint c d hc hd F)⟩
  left_inv _ := rfl
  right_inv _ := rfl


/-- Polynomial adjoint coordinates for an action in projective space.
The matrices T(g) may be arbitrarily rescaled at every group point.
Only the action of T(g) on rank-one endomorphisms by conjugation is tested. -/
structure ProjectiveAction (L : ReductiveOfKahlerType K) (c : Coordinates L.Y I) where
  matrix : L.G.Points → (I → ℂ) ≃ₗ[ℂ] (I → ℂ)
  represents : ∀ g y, ∃ a : ℂ, a ≠ 0 ∧
    matrix g (c.lift y).ofLp = a • (c.lift (L.act g y)).ofLp
  adjoint : ∀ v w : I → ℂ, ∀ i j,
    IsPoly L.G.coord (fun g => matrix g v i * (matrix g).symm w j)

private theorem nonzero_entry (f : I → ℂ) (hf : f ≠ 0) : ∃ i, f i ≠ 0 := by
  by_contra! h
  exact hf (funext h)

namespace ProjectiveAction

variable {c : Coordinates L.Y I}

/-- Near each g use an entry of the inverse matrix as a scalar factor.
The new homogeneous lift is then polynomial on the whole group. -/
theorem regular (a : ProjectiveAction L c) : RegularOrbits (L := L) c := by
  intro y g
  let v := (c.lift y).ofLp
  have hv : v ≠ 0 := by
    intro h
    exact c.nonzero y (by ext i; exact congrFun h i)
  obtain ⟨i,hi⟩ := nonzero_entry (a.matrix g v)
    (fun h => hv ((a.matrix g).injective (h.trans (map_zero _).symm)))
  obtain ⟨j,hj⟩ := nonzero_entry ((a.matrix g).symm v)
    (fun h => hv ((a.matrix g).symm.injective (h.trans (map_zero _).symm)))
  let p (t : L.G.Points) (k : I) := a.matrix t v k * (a.matrix t).symm v j
  refine ⟨fun t => p t i,p,a.adjoint v v i j,mul_ne_zero hi hj,fun k => a.adjoint v v k j,?_⟩
  intro t ht
  obtain ⟨u,hu,he⟩ := a.represents t y
  have hne : (a.matrix t).symm v j ≠ 0 := right_ne_zero_of_mul ht
  refine ⟨u * (a.matrix t).symm v j,mul_ne_zero hu hne,?_⟩
  funext k
  change a.matrix t (c.lift y).ofLp k * _ = _
  rw [he]
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

end ProjectiveAction


open Graphs.Suspension

local instance underlying (Y : ComplexManifold.{u}) :
    IsManifold 𝓘(ℝ,Y.model) ∞ Y.carrier := Subfibrations.realAtlasOfComplex _ _

variable [CompactSpace L.Y.carrier] [Nonempty L.Y.carrier] [Nonempty M.Y.carrier]

/-- With regular orbit maps, every flat geometric map on the path
quotients comes from a unique admissible map. -/
def geometricEquiv (c : Coordinates L.Y I) (d : Coordinates M.Y J)
    (hc : RegularOrbits (L := L) c) (hd : RegularOrbits (L := M) d) :
    Admissible.Hom L M ≃ PathCover.FlatMaps L M :=
  (admissibleEquiv c d hc hd).trans (PathCover.flatEquiv L M)

theorem geometric_inclusion (c : Coordinates L.Y I) (d : Coordinates M.Y J)
    (hc : RegularOrbits (L := L) c) (hd : RegularOrbits (L := M) d) (f : Admissible.Hom L M) :
    geometricEquiv c d hc hd f = PathCover.admissibleEmbedding L M f := rfl

/-- Application to projective actions, including actions without a
chosen lift through the general linear group. -/
def projectiveEquiv {c : Coordinates L.Y I} {d : Coordinates M.Y J}
    (a : ProjectiveAction L c) (b : ProjectiveAction M d) :
    Admissible.Hom L M ≃ PathCover.FlatMaps L M :=
  geometricEquiv c d a.regular b.regular

theorem projective_onTotal {c : Coordinates L.Y I} {d : Coordinates M.Y J}
    (a : ProjectiveAction L c) (b : ProjectiveAction M d) (f : Admissible.Hom L M)
    (x : L.Total) :
    (projectiveEquiv a b f).val.map ((PathCover.atlas K).identity L x) =
      (PathCover.atlas K).identity M (f.val.onTotal x) := rfl

end NonlinearBKNMorphism.ProjectiveMonodromy
