import NonlinearBKNMorphism.Geometry.HarmonicMetric.ReductionWeight
import NonlinearBKNMorphism.Geometry.HarmonicMetric.ReductionCalculus

/-!
# Polarized extension along the genuine induced connection

The metric on the anticanonical line extends the model polarization
and induces the connection of the given principal reduction.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Principal

open Filter Set Subfibrations NonlinearHodge.PaperGeometry
open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
open NzLean.RelativelyKahlerFibrations.Lemma426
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

open TopologicalSpace
open NzLean.RelativelyKahlerFibrations.Definition42
open Graphs Graphs.ComplexCoordinates Bochner Coupling.Global
open HarmonicMetric HarmonicMetric.VerticalDet MetricChart
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option maxSynthPendingDepth 12

variable {S H P : ComplexManifold.{0}} [Group H.carrier]
  {J K R W : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace R] [ChartedSpace W R]
  {π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier}
  {E X Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [MulAction H.carrier Y]
  [TopologicalSpace X] [ChartedSpace (S.model × E) X]
  [T2Space X] [SecondCountableTopology X] [IsManifold 𝓘(ℝ,S.model × E) ∞ X]
  [IsManifold 𝓘(ℂ,S.model × E) 1 X]
  [T2Space Y] [SecondCountableTopology Y] [IsManifold 𝓘(ℝ,E) ∞ Y] [IsManifold 𝓘(ℂ,E) 1 Y]
  (Q : AssociatedQuotient π E (S.model × E) Y X)
  (i : WeakReduction π J K W R)
  {F : ComplexFiberBundleOver S.model E X S.carrier Y}
  (base : Q.f = F.f) {d : QuotientDbar F}
  (C : BaseCover (dolbeaultJ F d)) (hC : C.toCover.Smooth) (hd : RealizesDbar F d)
  (g : FiberwiseKahlerMetric F)

local notation "B" => S.model
local notation "T" => P.model
local notation "G" => H.model
local notation "A" => S.model × E


open private underlyingDerivative from
  NonlinearBKNMorphism.Geometry.KahlerFibrations.EqualityOfInducedConnections

/-- In the model fiber the polarization metric, written relative to the
volume metric, has curvature Ω. The integer n is the tensor exponent. -/
def ModelClass (Ω : TwoForm E Y) (w : Y → ℝ) (n : ℕ) : Prop :=
  ∀ y a b, (n : ℝ) * (-(4 * Real.pi)⁻¹ *
    levi (modelLog w y Ω) (chartAt E y y) ![a,b]) = val Ω y ![a,b]

def Restricts (Ω : TwoForm E Y) (η : TwoForm (S.model × E) X) : Prop :=
  ∀ r y a b, val η (Q.q (i.inc r,y))
    ![D E A (fun t => Q.q (i.inc r,t)) y a,D E A (fun t => Q.q (i.inc r,t)) y b] =
    val Ω y ![a,b]

variable {Ω : TwoForm E Y} (hΩ : Isometric Q i base g Ω)
  (hp : ∀ (y : Y) (v : E), v ≠ 0 → 0 < val Ω y ![v,Complex.I • v])
  (w : Y → ℝ) (f : X → ℝ) (hf : ContMDiff 𝓘(ℝ,S.model × E) 𝓘(ℝ,ℝ) ∞ f)
  (he : ∀ (r : R) (y : Y), f (Q.q (i.inc r,y)) = w y)
  (n : ℕ) (hm : ModelClass Ω w n)

local notation "η" => Bochner.Line.Atlas.c₁ (Bochner.Line.Atlas.tensorPower
  (adjustedAtlas C hC hd g f hf) n)

include hp hΩ he hm in
theorem restricts : Restricts Q i Ω η := by
  intro r y a b
  let p := i.inc r
  let z := (chartAt T p p,chartAt E y y)
  let j := plot Q p y z
  have hj : Q.q (p,y) ∈ (C.atPoint j).e.source := by
    rw [← plot_center]
    exact C.mem _
  have hk := pull_germ (adjustedAtlas C hC hd g f hf) (plot_smooth Q p y)
  have hx : z.1 ∈ reducedLocus i p := ⟨r,((chartAt T p).left_inv (mem_chart_source T p)).symm⟩
  have hv := vertical_eq hk.1 (det_smooth Q C hd j p y hj)
    (det_nonzero Q i base C hC hd g j y hΩ hp r hj)
    (weight_germ Q i base C hC hd g hΩ hp w f hf he j y r hj) hx a b
  have h := hk.2 (0,a) (0,b)
  rw [hv,plot_vertical,plot_vertical,plot_center] at h
  rw [Line.Atlas.c₁_tensorPower]
  exact (congrArg ((n : ℝ) * ·) h.symm).trans (hm y a b)

variable (L : PrincipalConnection π) (L' : PrincipalConnection i.bundle)
  (hl : ∀ r b, L.horizontal (i.inc r) b = i.di r (L'.horizontal r b))

include hp hΩ he hl in
theorem mixed (r : R) (y : Y) (b : S.model) (a : E) :
    val η (Q.q (i.inc r,y))
      ![(associatedFamily Q L (Q.q (i.inc r,y))).val b,
        D E A (fun t => Q.q (i.inc r,t)) y a] = 0 := by
  let p := i.inc r
  let z := (chartAt T p p,chartAt E y y)
  let j := plot Q p y z
  have hj : Q.q (p,y) ∈ (C.atPoint j).e.source := by
    rw [← plot_center]
    exact C.mem _
  have hk := pull_germ (adjustedAtlas C hC hd g f hf) (plot_smooth Q p y)
  obtain ⟨hv,hi⟩ := through_pair i L L' hl r b
  have hz := mixed_zero hk.1 (det_smooth Q C hd j p y hj)
    (det_nonzero Q i base C hC hd g j y hΩ hp r hj)
    (weight_germ Q i base C hC hd g hΩ hp w f hf he j y r hj) hv hi a
  have h := hk.2 (L.horizontal p b,0) (0,a)
  rw [hz,mul_zero,plot_horizontal,plot_vertical,plot_center] at h
  rw [Line.Atlas.c₁_tensorPower]
  exact (congrArg ((n : ℝ) * ·) h.symm).trans (mul_zero _)

include hp hΩ he hm hl in
theorem symplectic :
    Reduction.Symplectic F.f (fun x b => (associatedFamily Q L x).val b) η := by
  intro x b a
  obtain ⟨r,y,rfl⟩ := representative Q i x
  let _ : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
  let u := Q.q (i.inc r,y)
  have hu (v : B) : D A B F.f u ((associatedFamily Q L u).val v) = v := by
    rw [← base]
    exact (underlyingDerivative (Q.holF u) _).trans ((associatedFamily Q L u).property v)
  let M := D E A (fun t => Q.q (i.inc r,t)) y
  apply orthogonal_unique (D A B F.f u) M _ b Module.finrank_prod
    (fun v => ⟨_,hu v⟩) (fun v => (vertical Q base (i.inc r) y v).property) _ _ (hu b)
  · exact mixed Q i base C hC hd g hΩ hp w f hf he n L L' hl r y b
  · intro v hv
    have hv' := restricts Q i base C hC hd g hΩ hp w f hf he n hm r y v (Complex.I • v)
    exact hv'.symm ▸ hp y v hv

end NonlinearBKNMorphism.Polarized.Principal
