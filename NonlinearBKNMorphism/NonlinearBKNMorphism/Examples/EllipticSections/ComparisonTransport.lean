import NonlinearBKNMorphism.Examples.EllipticSections.EllipticObstruction
import NonlinearBKNMorphism.Examples.EllipticSections.AffineObstruction
import NonlinearBKNMorphism.Geometry.Correspondence.MonodromyHorizontal

/-!
# The two suspensions cannot be identified with a reductive flat bundle

It suffices to test a proposed map of total spaces on the horizontal
leaves along the first period. Use the differential equation on the
actual monodromy quotient of a reductive object to compute its endpoint.
No comparison of abstract fundamental group homomorphisms is required.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.EllipticSections.Comparison

open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NonlinearBKNMorphism.Graphs.Suspension
open NonlinearBKNMorphism.Graphs.Suspension.PathCover
open Subexamples.Conic.Elliptic unitInterval
open scoped Manifold Topology ContDiff

universe u

local instance realModel (Y : ComplexManifold.{u}) : NormedSpace ℝ Y.model :=
  NormedSpace.restrictScalars ℝ ℂ Y.model
local instance realTower (Y : ComplexManifold.{u}) : IsScalarTower ℝ ℂ Y.model :=
  IsScalarTower.restrictScalars ℝ ℂ Y.model

attribute [local instance] underlyingReal

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K) [Nonempty L.Y.carrier]


/-- The horizontal equation on the quotient of the path cover. -/
def HorizontalImage (δ : Path K.s₀.as K.s₀.as) (x : I → (atlas K).Space L) : Prop :=
  (atlas K).project L ∘ x = δ ∧
    MDifferentiable (𝓡∂ 1) 𝓘(ℝ,K.S.model × L.Y.model) x ∧
    ∀ t v, mfderiv (𝓡∂ 1) 𝓘(ℝ,K.S.model × L.Y.model) x t v =
      (realConnection L).lift (x t) (mfderiv (𝓡∂ 1) 𝓘(ℝ,K.S.model) δ t v)

private theorem end_points {X Y : Type*} (ι : Y → X) (m : Y → Y)
    (p : Y → I → X) (h₀ : ∀ y, p y 0 = ι y) (h₁ : ∀ y, p y 1 = ι (m y))
    (e : Y → L.Y.carrier) (F : X → (atlas K).Space L)
    (he : ∀ y, F (ι y) = (atlas K).point L (origin K) (e y))
    (δ : Path K.s₀.as K.s₀.as) (hd : ∀ y, HorizontalImage L δ (F ∘ p y)) :
    ∃ a : K.PiOne, ∀ y, L.act (L.ρ a) (e y) = e (m y) := by
  let q := Path.Homotopic.Quotient.mk δ
  let a : K.PiOne := ⟨q,q.symm,q.trans_symm,q.symm_trans⟩
  refine ⟨a,fun y => ?_⟩
  obtain ⟨hp,hx,h⟩ := hd y
  have hstart : (F ∘ p y) 0 = (atlas K).point L (origin K) (e y) := by
    rw [Function.comp_apply,h₀,he]
  have hend := monodromy_of_horizontal L a δ rfl (F ∘ p y) (e y) hstart hp hx h
  rw [Function.comp_apply,h₁,he] at hend
  exact (atlas K).point_injective L (origin K) hend.symm

/-- Example 4.21. Even along the first period alone, a map intertwining
the horizontal equations cannot be biholomorphic on the reference fiber. -/
theorem no_affine_map (P : PeriodPair) {b : ℂ} (hb : b ≠ 0) (s : ℂ)
    (c : AffineRadical.LineChart L.Y)
    (F : Affine.Space P b → (atlas K).Space L)
    (he : ∀ y, F (Affine.fiber P b s y) =
      (atlas K).point L (origin K) (c.e.symm y))
    (δ : Path K.s₀.as K.s₀.as)
    (hd : ∀ y, HorizontalImage L δ
      (fun t => F (Affine.leaf P b y (s + (t : ℝ) • shift P (1,0))))) :
    False := by
  let p := fun (y : ℂ) (t : I) => Affine.leaf P b y (s + (t : ℝ) • shift P (1,0))
  have h₀ (y : ℂ) : p y 0 = Affine.fiber P b s y := by simp [p,Affine.leaf]
  have h₁ (y : ℂ) : p y 1 = Affine.fiber P b s (y+b) := by
    change Affine.leaf P b y (s + (1 : ℝ) • shift P (1,0)) = _
    rw [one_smul,Affine.leaf,Affine.monodromy,Translations.period_first]
  obtain ⟨a,ha⟩ := end_points L (Affine.fiber P b s) (fun y => y+b) p h₀ h₁ c.e.symm F he δ hd
  apply AffineRadical.no_translation L c hb (L.ρ a)
  intro z
  rw [AffineRadical.affineAction,ha,c.e.apply_symm_apply]

/-- Example 4.20. The obstruction already holds for any nonzero
translation on the elliptic fiber, including translations of finite order. -/
theorem no_elliptic_map (P M : PeriodPair) {b : Base M} (hb : b ≠ 0) (s : ℂ)
    (e : Base M ≃ L.Y.carrier)
    (h : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,L.Y.model) e)
    (h' : MDifferentiable 𝓘(ℂ,L.Y.model) 𝓘(ℂ,ℂ) e.symm)
    (F : Space P M b → (atlas K).Space L)
    (he : ∀ y, F (fiber P M b s y) = (atlas K).point L (origin K) (e y))
    (δ : Path K.s₀.as K.s₀.as)
    (hd : ∀ y, HorizontalImage L δ
      (fun t => F (leaf P M b y (s + (t : ℝ) • shift P (1,0))))) :
    False := by
  let p := fun (y : Base M) (t : I) => leaf P M b y (s + (t : ℝ) • shift P (1,0))
  have h₀ (y : Base M) : p y 0 = fiber P M b s y := by simp [p,leaf]
  have h₁ (y : Base M) : p y 1 = fiber P M b s (y+b) := by
    change leaf P M b y (s + (1 : ℝ) • shift P (1,0)) = _
    rw [one_smul,leaf,monodromy,Translations.period_first]
  obtain ⟨a,ha⟩ := end_points L (fiber P M b s) (fun y => y+b) p h₀ h₁ e F he δ hd
  have eq := ha 0
  rw [Monodromy.elliptic_action_trivial L.action e h h' L.holomorphic L.faithful
    L.connected (L.ρ a), zero_add,ReductiveOfKahlerType.act,map_one] at eq
  exact hb (e.injective eq.symm)

end NonlinearBKNMorphism.Examples.EllipticSections.Comparison
