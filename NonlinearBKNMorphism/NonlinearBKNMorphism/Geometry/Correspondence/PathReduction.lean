import NonlinearBKNMorphism.Geometry.Correspondence.OrbitReduction
import NonlinearBKNMorphism.Geometry.Correspondence.MonodromyDevelopment

/-!
# The principal suspension and the path quotient

Take the stabilizer of the Hermitian tensor on the model fiber and
apply the harmonic orbit reduction to the actual universal covering.
The resulting associated space identifies with the path suspension on
each representative.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NonlinearBKNMorphism.Coupling.Associated
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

universe u

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)

/-- The automorphism representation as an ordinary action. -/
@[instance_reducible] def structureAction : MulAction L.G.Points L.Y.carrier where
  smul := L.act
  one_smul y := by
    change L.act 1 y = y
    unfold ReductiveOfKahlerType.act
    rw [map_one]
    rfl
  mul_smul g h y := by
    change L.act (g*h) y = L.act g (L.act h y)
    unfold ReductiveOfKahlerType.act
    rw [map_mul]
    rfl

attribute [local instance] structureAction

theorem actionHol (g : L.G.Points) :
    MDifferentiable 𝓘(ℂ,L.Y.model) 𝓘(ℂ,L.Y.model) (fun y : L.Y.carrier => g • y) :=
  (show ComplexManifold.HolomorphicMap L.Y L.Y from (L.action g).asIso.hom).holomorphic

/-- The first paper uses a common universe for the group and fiber.
Lift the matrix group for that action, then restrict along the equivalence. -/
@[instance_reducible] def tensorAction : MulAction L.G.Points (SuspendedMetric.Tensor L.Y) :=
  let e : ULift.{u} L.G.Points ≃* L.G.Points := MulEquiv.ulift
  let _ := MulAction.compHom L.Y.carrier e.toMonoidHom
  let _ := SuspendedMetric.pullAction L.Y (fun g : ULift.{u} L.G.Points => actionHol L g.down)
  MulAction.compHom (SuspendedMetric.Tensor L.Y) e.symm.toMonoidHom

attribute [local instance] tensorAction

variable (form : SuspendedMetric.Tensor L.Y)

abbrev stabilizer := MulAction.stabilizer L.G.Points form

local notation "G" => ReductiveGroup.Points (ReductiveOfKahlerType.G L)
local notation "K₀" => stabilizer L form

theorem sameStabilizer : (K₀ : Set G) = metricStabilizer L.G L.Y L.action form := by
  ext g
  change g • form = form ↔ ∀ (y : L.Y.carrier) (v w : L.Y.model),
    form.eval (g • y, SuspendedMetric.jac L.Y (g • ·) y v, SuspendedMetric.jac L.Y (g • ·) y w) =
      form.eval (y,v,w)
  rw [smul_eq_iff_eq_inv_smul]
  constructor
  · intro h y v w
    have e := congrArg (fun f => SuspendedMetric.Tensor.eval f (y,v,w)) h.symm
    change form.eval ((g⁻¹)⁻¹ • y, SuspendedMetric.jac L.Y ((g⁻¹)⁻¹ • ·) y v,
      SuspendedMetric.jac L.Y ((g⁻¹)⁻¹ • ·) y w) = form.eval (y,v,w) at e
    rwa [inv_inv] at e
  · intro h
    symm
    apply congrArg (SuspendedMetric.Tensor.mk (Y := L.Y))
    funext t
    obtain ⟨y,v,w⟩ := t
    change form.eval ((g⁻¹)⁻¹ • y, SuspendedMetric.jac L.Y ((g⁻¹)⁻¹ • ·) y v,
      SuspendedMetric.jac L.Y ((g⁻¹)⁻¹ • ·) y w) = form.eval (y,v,w)
    rw [inv_inv,h]


theorem exists_model :
    ∃ w : SuspendedMetric.Tensor L.Y, SuspendedMetric.Kahler L.Y w ∧
      L.G.CompactRealForm (stabilizer L w : Set G) := by
  obtain ⟨w,hw,hK⟩ := L.hasMetric
  exact ⟨w,hw,by rw [sameStabilizer]; exact hK⟩


variable (H : PathCover K → L.G.Points ⧸ stabilizer L form)
    (equiv : ∀ γ : K.PiOne, ∀ p : PathCover K, H (γ • p) = L.ρ γ • H p)

abbrev Frames := OrbitReduction.Principal L.ρ (PathCover K)

abbrev CompactFrames := OrbitReduction.Reduced L.ρ form H equiv

def orbitReduction : Reduction K₀ G (CompactFrames L form H equiv) (Frames L) L.Y.carrier K.S.carrier :=
  OrbitReduction.reduction L.Y.carrier L.ρ form H equiv endpoint (fun _ _ => rfl)
    (onto K) (fun _ _ h => CoverAtlas.transitive h) free

local notation "D" => atlas K

theorem exact_classes (p : PathCover K) (y : L.Y.carrier)
    (q : PathCover K) (z : L.Y.carrier) :
    (D).point L p y = (D).point L q z ↔
      ∃ γ : K.PiOne, γ • p = q ∧ L.ρ γ • y = z := by
  constructor
  · intro h
    obtain ⟨γ,e⟩ := CoverAtlas.exact_relation L (a := (p,y)) (b := (q,z)) h
    exact ⟨γ,congrArg Prod.fst e.symm,congrArg Prod.snd e.symm⟩
  · rintro ⟨γ,rfl,rfl⟩
    exact ((D).point_orbit L γ p y).symm

def associatedEquiv : (D).Space L ≃ Total G (Frames L) L.Y.carrier :=
  OrbitReduction.identify L.ρ ((D).point L) ((D).onto L) (exact_classes L)

theorem associatedEquiv_apply (p : PathCover K) (y : L.Y.carrier) :
    associatedEquiv L ((D).point L p y) = OrbitReduction.associate L.ρ p y :=
  OrbitReduction.identify_apply L.ρ ((D).point L) ((D).onto L) (exact_classes L) p y


theorem frame_coordinate (p : PathCover K) (q : CompactFrames L form H equiv)
    (hq : (orbitReduction L form H equiv).π q.val = endpoint p) :
    ∃ g : G, g • form = HarmonicReduction.family form H p ∧
      ∀ y z, associatedEquiv L ((D).point L p y) = Coupling.Associated.point G q.val z ↔ z = g⁻¹ • y := by
  have horb (p q : PathCover K) (h : endpoint p = endpoint q) :
      ∃ γ : K.PiOne, γ • p = q := CoverAtlas.transitive h
  obtain ⟨g,hg⟩ := OrbitReduction.frame_over L.ρ endpoint (fun _ _ => rfl) horb p q.val hq
  refine ⟨g,?_,?_⟩
  · have h := q.property
    rw [← hg] at h
    exact h
  · intro y z
    rw [associatedEquiv_apply,← hg,← OrbitReduction.associate_in_frame]
    constructor
    · intro h
      obtain ⟨γ,hγ,he⟩ := OrbitReduction.associate_exact L.ρ h
      rw [free γ p hγ,map_one,one_smul] at he
      exact (inv_smul_eq_iff.mpr he).symm
    · rintro rfl
      rw [smul_inv_smul]


/-- At a lift the form in every reduced frame is exactly the tensor
in the orbit family from the first paper. -/
theorem in_frame (p : PathCover K) (g : G)
    (hg : OrbitReduction.frame L.ρ p g ∈ OrbitReduction.domain L.ρ form H equiv)
    (y : L.Y.carrier) (v w : L.Y.model) :
    form.eval (g⁻¹ • y, SuspendedMetric.jac L.Y (g⁻¹ • ·) y v,
      SuspendedMetric.jac L.Y (g⁻¹ • ·) y w) =
      (HarmonicReduction.family form H p).eval (y,v,w) :=
  congrArg (fun t : SuspendedMetric.Tensor L.Y => t.eval (y,v,w))
    (show g • form = HarmonicReduction.family form H p from hg)

end NonlinearBKNMorphism.Graphs.Suspension.PathCover

