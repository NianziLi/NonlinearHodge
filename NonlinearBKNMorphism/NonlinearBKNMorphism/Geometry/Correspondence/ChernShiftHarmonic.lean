import NonlinearBKNMorphism.Geometry.Correspondence.ChernShiftFrame
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.NonlinearHarmonicBundle

/-!
# Ordinary harmonicity on a fixed compatible atlas

The flat lift and the holomorphic Higgs structure have the same vertical
complex structure. The component equations use the Chern partial of the
Higgs side. The common metric and atlas are kept throughout the comparison.
-/


noncomputable section

open NonlinearHodge.PaperGeometry
open ComplexFiberBundle.Geometry.HarmonicMetrics
open ComplexFiberBundle.Geometry.HarmonicMetrics.Simpson
open Filter
open scoped Manifold Topology ContDiff

namespace NonlinearBKNMorphism.HarmonicMetric.ChernShift

universe u

variable {X S Y : ComplexManifold.{u}} {f : X.carrier → S.carrier}
  {H C : ComplexFamily X S} {J : Family X X} {θ : Family X S}
  {g : Tensor2 X} {A : OrdinaryContext X S f} {P Q : BundleOneForm A}

/-- Unshifted component equations of the Chern and Higgs reconstruction. -/
def ChernPresentation (A : OrdinaryContext X S f) (H : ComplexFamily X S)
    (J : Family X X) (θ : Family X S) (g : Tensor2 X) : Prop :=
  ∃ (h : Tensor2 A.Y) (C : ComplexFamily X S) (P Q : BundleOneForm A),
    ModelKahler A.Y h ∧
    (∀ V ∈ A.K.fields, InfinitesimalIsometry A.Y h V) ∧
    SymplecticLift X S f g C ∧
    SmoothSymmetryBundle A ∧
    (∀ a ∈ A.atlas, UnitaryChart X S A.Y f g h a ∧ ChernFrame A H C J θ P Q a) ∧
    ∀ a ∈ A.atlas, ∀ b ∈ A.atlas, CompatibleCharts X S A.Y f A.K a b

theorem ordinary_iff (hH : FlatHolomorphic X S f H)
    (hθ : HolomorphicHiggs X S f J θ) (hg : FiberMetric X S f H g) :
    OrdinarySimpson X S f A H J θ g ↔ ChernPresentation A H J θ g := by
  constructor
  · rintro ⟨h,C,P,Q,hh,hi,hc,hs,hu,hk⟩
    refine ⟨h,C,P,Q,hh,hi,hc,hs,?_,hk⟩
    intro a ha
    obtain ⟨hm,he⟩ := hu a ha
    exact ⟨hm,(frame_equations_iff hH hθ hg hc hh hm).mp he⟩
  · rintro ⟨h,C,P,Q,hh,hi,hc,hs,hu,hk⟩
    refine ⟨h,C,P,Q,hh,hi,hc,hs,?_,hk⟩
    intro a ha
    obtain ⟨hm,he⟩ := hu a ha
    exact ⟨hm,(frame_equations_iff hH hθ hg hc hh hm).mpr he⟩

/-- Flatness and Higgs integrability at the specified metric, with exactly
the same unitary atlas and the same complex structures on both sides. -/
theorem fixed_metric_iff (hg : FiberMetric X S f H g) :
    (FlatHolomorphic X S f H ∧ HolomorphicHiggs X S f J θ ∧
      OrdinarySimpson X S f A H J θ g) ↔
    (FlatHolomorphic X S f H ∧ HolomorphicHiggs X S f J θ ∧
      ChernPresentation A H J θ g) := by
  constructor
  · rintro ⟨hH,hθ,h⟩
    exact ⟨hH,hθ,(ordinary_iff hH hθ hg).mp h⟩
  · rintro ⟨hH,hθ,h⟩
    exact ⟨hH,hθ,(ordinary_iff hH hθ hg).mpr h⟩

/-- In the ordinary branch of the first paper the two connection
identities and integrability give precisely a nonlinear harmonic bundle
over the specified pair. -/
theorem over_pair_iff (R : AtlasRepresentative X S f) (D : FlatHiggsPair X S f) :
    (∃ B : NonlinearHarmonicBundle S (Sum.inl R), B.pair = D) ↔
    SameVertical X S f D.complexB ∧
    ∃ (T : R.TransitionMaps) (β σ : Family X X) (g : Tensor2 X),
      FiberMetric X S f D.connection g ∧
      FiberKahler X S f D.connection (complexA X) g ∧
      FiberKahler X S f D.connection D.complexB g ∧
      IsometricTwist X S f D.connection D.complexB g β σ ∧
      (∀ x u, Vertical X S f x u → β x u = u) ∧
      ChernPresentation (R.withTransitions T) D.connection D.complexB D.theta g := by
  rw [NonlinearHarmonicBundle.overPair_iff]
  change Related X S f (Sum.inl R) D.connection D.complexB D.theta ↔ _
  rw [related_ordinary]
  constructor
  · rintro ⟨T,h⟩
    obtain ⟨hv,β,σ,g,hg,ha,hb,hi,he,ho⟩ :=
      (relatedWith_ordinary_iff _ _ _ _ _ _ _).mp h
    exact ⟨hv,T,β,σ,g,hg,ha,hb,hi,he,(ordinary_iff D.flat D.higgs hg).mp ho⟩
  · rintro ⟨hv,T,β,σ,g,hg,ha,hb,hi,he,ho⟩
    exact ⟨T,(relatedWith_ordinary_iff _ _ _ _ _ _ _).mpr
      ⟨hv,β,σ,g,hg,ha,hb,hi,he,(ordinary_iff D.flat D.higgs hg).mpr ho⟩⟩


end NonlinearBKNMorphism.HarmonicMetric.ChernShift
