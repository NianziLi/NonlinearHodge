import NonlinearBKNMorphism.Geometry.HarmonicMetric.PolarizedSlices
import NonlinearBKNMorphism.Geometry.HarmonicMetric.ScalarRigidity
import NonlinearBKNMorphism.Geometry.HarmonicMetric.PolarizationIso

/-!
# Relative cscK forms in an anticanonical polarization

We assume a smooth family of fiberwise cscK metrics in the given
polarization class. No extension or smoothly varying choice of potentials
is required. For each compact complex fiber, the trace of the normalized
Ricci form is constant. The ddᶜ lemma and the line energy formula force
the difference between the fiber form and the appropriate multiple of
that Ricci form to vanish. The relative determinant curvature therefore
gives the desired global extension.
-/

noncomputable section
open Filter TopologicalSpace Set
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

namespace NonlinearBKNMorphism.HarmonicMetric

set_option maxHeartbeats 1000000

variable {B E X S Y : Type}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}
  {D : QuotientDbar P}

local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Definition42
open Graphs Graphs.ComplexCoordinates Bochner

namespace VerticalDet

variable (C : BaseCover (dolbeaultJ P D)) (hC : C.toCover.Smooth)
  (hD : RealizesDbar P D)

local notation "IM" => 𝓘(ℂ,B × E)
local notation "IR" => 𝓘(ℝ,B × E)

open Subfibrations Coupling.Global
open Graphs.Hamiltonian MetricChart
local notation "A" => B × E
local instance polarFamilyDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

open Polarized.Potential Slices

variable [IsManifold 𝓘(ℂ,B × E) 1 X] (g : FiberwiseKahlerMetric P)
  (K : Bochner.Line.Atlas (B × E) X)

local notation "ρ" => Bochner.Line.Atlas.c₁ (detAtlas C hC hD g)
local notation "j" => inc C hC hD
local notation "tangentMap" => tangent C hC hD

/-- Smooth fiberwise Kähler metric in the polarization class, with
scalar curvature constant on each fiber. The scalar curvature is the
trace of the restriction of the relative determinant curvature, in
view of `chern_vertical`. -/
def FiberwiseCscK : Prop :=
  ∀ s, ∃ (ωF : TwoForm E (Fiber C hC hD s))
      (hωF : Subfibrations.Hermitian (baseComplex E (Fiber C hC hD s)) ωF),
    ClosedTwo ωF ∧
    (∀ x v w, val ωF x ![v,w] =
      g.omegaRel.form (j s x) (tangentMap s x v) (tangentMap s x w)) ∧
    ExactTwo (ωF - pullTwo E (j s) K.c₁) ∧
    ∀ x y, tr ωF hωF (pullTwo E (j s) ρ) x = tr ωF hωF (pullTwo E (j s) ρ) y

variable [CompactSpace Y] (n : ℕ)
  (e : Bochner.Line.Atlas.FrameIso K ((detAtlas C hC hD g).tensorPower n))
  (hs : FiberwiseCscK C hC hD g K)

include e in
omit [CompactSpace Y] in
private theorem class_reverse :
    ExactTwo (((detAtlas C hC hD g).tensorPower n).c₁ - K.c₁) := by
  let T := ((detAtlas C hC hD g).tensorPower n).c₁
  have he : T - K.c₁ = (-1 : ℝ) • (K.c₁ - T) := by
    funext y
    apply ContinuousAlternatingMap.ext
    intro v
    change val T y v - val K.c₁ y v = (-1 : ℝ) * (val K.c₁ y v - val T y v)
    ring
  change ExactTwo (T - K.c₁)
  rw [he]
  exact e.c₁_exact.smul (-1)

include e hs in
theorem cscK_restricts (x : X) (a b : verticalSpace B E P.f x) :
    (n : ℝ) * val ρ x ![a.val,b.val] = g.omegaRel.form x a b := by
  let s := P.f x
  obtain ⟨ωF,hωF,hc,hres,hclass,htr⟩ := hs s
  have h₁ : ExactTwo ((n : ℝ) • pullTwo E (j s) ρ - pullTwo E (j s) K.c₁) := by
    have h := class_reverse C hC hD g K n e
    rw [Bochner.Line.Atlas.c₁_tensorPower] at h
    exact h.pull (Slices.smooth C hC hD s)
  have h₂ := hclass.sub h₁
  rw [sub_sub_sub_cancel_right] at h₂
  have ht : TypeEleven (baseComplex E (Fiber C hC hD s)) (pullTwo E (j s) ρ) := by
    intro t
    change ∀ v w : E, val (pullTwo E (j s) ρ) t ![Complex.I • v,Complex.I • w] =
      val (pullTwo E (j s) ρ) t ![v,w]
    intro v w
    rw [val_pull,val_pull,Slices.complex,Slices.complex]
    exact (detAtlas C hC hD g).type_c₁ _ _ _
  have he := proportional ωF hωF hc ht h₂ htr
  let y : Fiber C hC hD s := (⟨x,rfl⟩ : {z : X // P.f z = s})
  obtain ⟨v,hv⟩ := tangent_onto C hC hD s y a
  obtain ⟨w,hw⟩ := tangent_onto C hC hD s y b
  have hh := hres y v w
  rw [he,hv,hw] at hh
  change (n : ℝ) * val (pullTwo E (j s) ρ) y ![v,w] = _ at hh
  rw [val_pull] at hh
  have hv' : Coupling.Global.D E A (j s) y v = a.val := congrArg Subtype.val hv
  have hw' : Coupling.Global.D E A (j s) y w = b.val := congrArg Subtype.val hw
  rw [hv',hw'] at hh
  exact hh

include e hs in
theorem cscK_einstein (hn : 0 < n) : Einstein C hC g (n : ℝ)⁻¹ := by
  apply (einstein_iff C hC hD g _).mpr
  intro x a b
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← cscK_restricts C hC hD g K n e hs x a b,inv_mul_cancel_left₀ hn']
  rfl

include e hs in
theorem cscK_extension :
    ∃ ωX : TwoForm A X, SmoothTwo ωX ∧ ClosedTwo ωX ∧
      TypeEleven (baseComplex A X) ωX ∧ ExactTwo (ωX - K.c₁) ∧
      ∀ (x : X) (a b : verticalSpace B E P.f x),
        val ωX x ![a.val,b.val] = g.omegaRel.form x a b := by
  let L := (detAtlas C hC hD g).tensorPower n
  refine ⟨L.c₁,L.smooth_c₁,L.closed_c₁,L.type_c₁,class_reverse C hC hD g K n e,?_⟩
  rw [show L.c₁ = (n : ℝ) • ρ from Bochner.Line.Atlas.c₁_tensorPower _ _]
  exact cscK_restricts C hC hD g K n e hs

variable [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace S] [BorelSpace S] [CompactSpace S]
  (Ω : TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
local instance polarFamilyBase : IsManifold IB ∞ S := realBaseSmooth B S

include e hs in
/-- The cscK family branch of Example 3.7. -/
theorem degree_from_cscK (hn : 0 < Module.finrank ℂ B)
    (hd : ClosedPowerOn Ω (Module.finrank ℂ B - 1)) :
    ∃ ωX : TwoForm A X, SmoothTwo ωX ∧ ClosedTwo ωX ∧
      TypeEleven (baseComplex A X) ωX ∧ ExactTwo (ωX - K.c₁) ∧
      (∀ (x : X) (a b : verticalSpace B E P.f x),
        val ωX x ![a.val,b.val] = g.omegaRel.form x a b) ∧
      ∀ (R : BaseCover (dolbeaultJ P D)) (hR : R.toCover.Smooth) (k : FiberwiseKahlerMetric P)
        (u : SmoothSection B E P.f),
        wedgeDegree Ω hΩ (sectionForm u (fun x => bilinear (val ωX x))) =
          (n : ℝ) * tangentDegree R hR hD k Ω hΩ u := by
  obtain ⟨ωF,h₁,h₂,h₃,h₄,h₅⟩ := cscK_extension C hC hD g K n e hs
  exact ⟨ωF,h₁,h₂,h₃,h₄,h₅,fun R hR k u =>
    degree_polarization_iso C hC hD g n K e Ω hΩ u hn hd R hR k ωF h₁ h₄⟩

end VerticalDet
end NonlinearBKNMorphism.HarmonicMetric

