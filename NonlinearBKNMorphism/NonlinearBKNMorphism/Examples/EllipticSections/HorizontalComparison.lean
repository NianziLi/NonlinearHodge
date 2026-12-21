import NonlinearBKNMorphism.Examples.EllipticSections.ComparisonTransport
import NonlinearBKNMorphism.Examples.EllipticSections.UnifiedSuspensions
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Connection-preserving maps of the two translation suspensions

Apply the obstruction to reductive monodromy directly to maps of bundles.
The equation along the first period is a consequence of the differential
of the map intertwining the horizontal lifts, including at the endpoints.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.EllipticSections.Comparison

open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NonlinearBKNMorphism.Graphs.Suspension
open NonlinearBKNMorphism.Graphs.Suspension.PathCover
open Sections
open Subexamples.Conic.Elliptic TranslationFrame unitInterval
open scoped Manifold Topology ContDiff

universe u

attribute [local instance] realModel realTower underlyingReal

local notation "T" => 𝓘(ℝ,ℂ × ℂ)
local notation "R" => 𝓘(ℝ,ℂ)

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K) [Nonempty L.Y.carrier]
variable {P : PeriodPair} {Z : Type} [TopologicalSpace Z] [ChartedSpace (ℂ × ℂ) Z] [IsManifold T ∞ Z]
    {f : Z → Base P} (H : RealConnection ℂ ℂ f)
    (g : Base P → K.S.carrier) (F : Z → (atlas K).Space L)

structure PreservesConnection : Prop where
  base : MDifferentiable R 𝓘(ℝ,K.S.model) g
  total : MDifferentiable T 𝓘(ℝ,K.S.model × L.Y.model) F
  covers : ∀ x, (atlas K).project L (F x) = g (f x)
  lifts : ∀ x v, mfderiv T 𝓘(ℝ,K.S.model × L.Y.model) F x (H.lift x v) =
    (realConnection L).lift (F x) (mfderiv R 𝓘(ℝ,K.S.model) g (f x) v)

def segment (P : PeriodPair) (s : ℂ) (t : I) := s + (t : ℝ) • shift P (1,0)

theorem segment_smooth (P : PeriodPair) (s : ℂ) :
    MDifferentiable (𝓡∂ 1) R (segment P s) := by
  have h : MDifferentiable 𝓘(ℝ,ℝ) R (fun v : ℝ => s + v • shift P (1,0)) :=
    mdifferentiable_iff_differentiable.mpr (by fun_prop)
  exact h.comp (contMDiff_subtypeVal_Icc.mdifferentiable one_ne_zero)

theorem projection_smooth (P : PeriodPair) : MDifferentiable R R (projection P) :=
  (real_smooth (fun z => (atlas_projection P z).mdifferentiableAt)).mdifferentiable (by simp)

theorem projection_realD (P : PeriodPair) (s b : ℂ) :
    mfderiv R R (projection P) s b = b := by
  have h := atlas_projection P s
  have e := real_derivative h.mdifferentiableAt (projection_smooth P s) b
  rw [h.mfderiv] at e
  exact e

variable {L H g F}

namespace PreservesConnection

variable (h : PreservesConnection L H g F)

include h in
theorem based {s : ℂ} {x : Z} (hx : f x = projection P s) {y : L.Y.carrier}
    (hy : F x = (atlas K).point L (origin K) y) : g (projection P s) = K.s₀.as := by
  rw [← hx,← h.covers,hy,CoverAtlas.project_point]
  rfl

def loop (s : ℂ) (hg : g (projection P s) = K.s₀.as) (h : PreservesConnection L H g F) :
    Path K.s₀.as K.s₀.as where
  toFun := g ∘ (projection P ∘ segment P s)
  source' := by
    change g (projection P (s + (0:ℝ) • shift P (1,0))) = _
    rw [zero_smul,add_zero,hg]
  target' := by
    change g (projection P (s + (1:ℝ) • shift P (1,0))) = _
    rw [one_smul,map_add,shift_zero,add_zero,hg]
  continuous_toFun := h.base.continuous.comp
    ((projection_smooth P).continuous.comp (segment_smooth P s).continuous)

include h in
theorem first_period (s : ℂ) (hg : g (projection P s) = K.s₀.as)
    (p : ℂ → Z) (hp : MDifferentiable R T p)
    (ht : ∀ z, f (p z) = projection P z)
    (hd : ∀ z (v : ℂ), mfderiv R T p z v = H.lift (p z) v) :
    HorizontalImage L (loop s hg h) (F ∘ (p ∘ segment P s)) := by
  refine ⟨?_,h.total.comp (hp.comp (segment_smooth P s)),?_⟩
  · funext t
    change (atlas K).project L (F (p (segment P s t))) = g (projection P (segment P s t))
    rw [h.covers,ht]
  intro t v
  let u := segment P s
  let z := u t
  let w : ℂ := mfderiv (𝓡∂ 1) R u t v
  have hu := segment_smooth P s t
  have hq := projection_smooth P
  change mfderiv (𝓡∂ 1) 𝓘(ℝ,K.S.model × L.Y.model) (F ∘ (p ∘ u)) t v =
    (realConnection L).lift (F (p z)) (mfderiv (𝓡∂ 1) 𝓘(ℝ,K.S.model) (g ∘ (projection P ∘ u)) t v)
  rw [mfderiv_comp t (h.total (p z)) ((hp z).comp t hu),
    mfderiv_comp t (hp z) hu,mfderiv_comp t (h.base (projection P z)) ((hq z).comp t hu),
    mfderiv_comp t (hq z) hu]
  change mfderiv T 𝓘(ℝ,K.S.model × L.Y.model) F (p z) (mfderiv R T p z w) =
    (realConnection L).lift (F (p z)) (mfderiv R 𝓘(ℝ,K.S.model) g (projection P z)
      (mfderiv R R (projection P) z w))
  rw [hd,projection_realD]
  refine (h.lifts (p z) w).trans ?_
  exact congrArg (fun x => (realConnection L).lift (F (p z))
    (mfderiv R 𝓘(ℝ,K.S.model) g x w)) (ht z)

end PreservesConnection

attribute [local instance] TranslationFrame.realBase TranslationFrame.realElliptic

theorem no_elliptic_connection (L : ReductiveOfKahlerType K) [Nonempty L.Y.carrier]
    (P M : PeriodPair) {a : Base M} (ha : a ≠ 0) (s : ℂ)
    (e : Base M ≃ L.Y.carrier)
    (he : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,L.Y.model) e)
    (he' : MDifferentiable 𝓘(ℂ,L.Y.model) 𝓘(ℂ,ℂ) e.symm)
    (g : Base P → K.S.carrier) (F : Space P M a → (atlas K).Space L)
    (h : PreservesConnection L (ellipticFrame P M a).connection g F)
    (hf : ∀ y, F (fiber P M a s y) = (atlas K).point L (origin K) (e y)) : False := by
  have hg := h.based (x := fiber P M a s 0) (s := s) (project_fiber P M a s 0) (hf 0)
  apply no_elliptic_map L P M ha s e he he' F hf (PreservesConnection.loop s hg h)
  intro y
  have hs : MDifferentiable R T (leaf P M a y) :=
    (real_smooth (fun t => (leaf_derivative P M a y t).mdifferentiableAt)).mdifferentiable (by simp)
  exact h.first_period s hg _ hs (fun z => project_fiber P M a z y) (elliptic_leaf P M a y)

open scoped _root_.NonlinearBKNMorphism.Examples.EllipticSections.Affine

attribute [local instance] TranslationFrame.realAffine

theorem no_affine_connection (L : ReductiveOfKahlerType K) [Nonempty L.Y.carrier]
    (P : PeriodPair) {b : ℂ} (hb : b ≠ 0) (s : ℂ) (c : AffineRadical.LineChart L.Y)
    (g : Base P → K.S.carrier) (F : Affine.Space P b → (atlas K).Space L)
    (h : PreservesConnection L (Affine.affineFrame P b).connection g F)
    (hf : ∀ y, F (Affine.fiber P b s y) = (atlas K).point L (origin K) (c.e.symm y)) :
    False := by
  have hg := h.based (x := Affine.fiber P b s 0) (s := s) (Affine.project_fiber P b s 0) (hf 0)
  apply no_affine_map L P hb s c F hf (PreservesConnection.loop s hg h)
  intro y
  have hs : MDifferentiable R T (Affine.leaf P b y) :=
    (real_smooth (fun t => (Affine.leaf_derivative P b y t).mdifferentiableAt)).mdifferentiable
      (by simp)
  exact h.first_period s hg _ hs (fun z => Affine.project_fiber P b z y) (affine_leaf P b y)


end NonlinearBKNMorphism.Examples.EllipticSections.Comparison
