import NonlinearBKNMorphism.Geometry.Subfibrations.GermCoordinates

/-!
The nonlinear defect is represented by one vertical (1,0) tangent,
independently of the adapted coordinate. Its transformation law holds at
every point of the variation, including non-holomorphic translates.
-/

noncomputable section
open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Subfibrations

open Linearization Linearization.Curved Graphs Variation
open NonlinearHodge.PaperGeometry.LocalDolbeault
open NzLean.ComplexGeometry.AssociatedBundle

set_option maxHeartbeats 900000

universe u v w z t d
variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)

variable {E : Type d} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {T : Type t} [TopologicalSpace T] [ChartedSpace E T]
    {D : QuotientDbar P}

local notation "IE" => 𝓘(ℝ,E)

namespace ImmersedFamily

variable {F : ImmersedFamily (dolbeaultJ P D) E T}
    {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
    [IsScalarTower ℝ ℂ G]

variable {R : Type u} [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedSpace ℂ R]
    [IsScalarTower ℝ ℂ R]

local notation "IR" => 𝓘(ℝ,R)

namespace FamilyChart
variable (a : FamilyChart F R) (C : ProductChart P G) {y : R}


variable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedSpace ℂ H]
    [IsScalarTower ℝ ℂ H] (L : ProductChart P H) {q : R × G}
local notation "IQ" => 𝓘(ℝ,R × G)

omit [IsScalarTower ℝ ℂ E]

private def correction (D : QuotientDbar P) (x : X) (v r : RealT B V x)
    (h : (dolbeaultJ P D).J x v - r ∈ verticalSpace B V P.f x) : P.T10 x :=
  (2 : ℂ)⁻¹ • (Complex.I • graph10 P x ⟨(dolbeaultJ P D).J x v - r,h⟩)

private theorem correction_frame {x : X} (hx : x ∈ C.c.source)
    {s : S} (hs : P.f x ∈ (chartAt B s).source) (b : B) (v r : RealT B V x)
    (hv : bundleD (B := B) (V := V) P.f x v =
      Linearization.baseD (chartAt B s).symm (chartAt B s (P.f x)) b)
    (h : (dolbeaultJ P D).J x v - r ∈ verticalSpace B V P.f x) :
    C.frame hx (correction D x v r h) =
      Relative.gamma D C s b (chartAt B s (P.f x),C.g x) -
      splitC false (fiberComponentD B V C.g x v) (fiberComponentD B V C.g x r) := by
  let z : verticalSpace B V P.f x := ⟨(dolbeaultJ P D).J x v - r,h⟩
  have he : C.frame hx (graph10 P x z) = fiberComponentD B V C.g x z.val :=
    C.coordinate_graph hx z
  rw [Relative.gamma_apply D C s hx hs b v hv,correction,map_smul,map_smul]
  change (2 : ℂ)⁻¹ • (Complex.I • C.frame hx (graph10 P x z)) = _
  rw [he]
  let J := (dolbeaultJ P D).J x
  let L := fiberComponentD B V C.g x
  change (2 : ℂ)⁻¹ • (Complex.I • L (J v - r)) =
    (2 : ℂ)⁻¹ • (L v + Complex.I • L (J v)) - (2 : ℂ)⁻¹ • (L v + Complex.I • L r)
  simp only [map_sub,smul_sub,smul_add]
  abel

/-- The defect of each translated map transforms by the vertical
Jacobian between the two target coordinate systems. -/
theorem nonlinear (hq : q ∈ a.tube C) (hl : a.vary C q ∈ L.c.source) (w : R) :
    Relative.gamma D L a.s (a.p w) (a.p q.1,a.changed C L q) =
      delta false (a.changed C L) q (w,0) +
        matrix (a.changed C L) q.1 q.2
          (Relative.gamma D C a.s (a.p w) (a.p q.1,a.fiber C q.1 + q.2) -
            delta false (a.fiber C) q.1 w) := by
  let v : RealT B V (a.vary C q) := a.velocity C q (w,0)
  let r : RealT B V (a.vary C q) := a.velocity C q (Complex.I • w,0)
  have hb : P.f (a.vary C q) ∈ (chartAt B a.s).source := by
    rw [a.vary_base C hq]
    exact a.maps _ (a.c.map_target hq.1.1)
  have hb' : chartAt B a.s (P.f (a.vary C q)) = a.p q.1 := by
    rw [a.vary_base C hq,a.base hq.1.1]
  have hv : bundleD (B := B) (V := V) P.f (a.vary C q) v =
      Linearization.baseD (chartAt B a.s).symm (chartAt B a.s (P.f (a.vary C q))) (a.p w) := by
    rw [hb']
    exact (a.velocity_base C hq (w,0)).trans (a.project hq.1.1 w)
  have hr : (dolbeaultJ P D).J (a.vary C q) v - r ∈ verticalSpace B V P.f (a.vary C q) := by
    change bundleD (B := B) (V := V) P.f (a.vary C q) _ = 0
    rw [map_sub,(dolbeaultJ P D).base]
    unfold v r
    rw [a.velocity_base C hq,a.velocity_base C hq]
    change Complex.I • F.π _ (a.back _ w) - F.π _ (a.back _ (Complex.I • w)) = 0
    rw [a.back_I hq.1.1,map_smul,sub_self]
  have hm : a.vary C q ∈ C.c.source := C.c.map_target hq.2
  have hc := correction_frame C hm hb (a.p w) v r hv hr
  have hd := correction_frame L hl hb (a.p w) v r hv hr
  have hc' : splitC false (fiberComponentD B V C.g (a.vary C q) v)
      (fiberComponentD B V C.g (a.vary C q) r) = delta false (a.fiber C) q.1 w := by
    unfold v r
    rw [a.velocity_fiber C hq,a.velocity_fiber C hq,add_zero,add_zero]
    rfl
  have hd' : splitC false (fiberComponentD B V L.g (a.vary C q) v)
      (fiberComponentD B V L.g (a.vary C q) r) = delta false (a.changed C L) q (w,0) := by
    unfold v r delta
    rw [Prod.smul_mk,smul_zero,a.changed_D C L hq hl,a.changed_D C L hq hl]
  rw [hb',a.vary_fiber C hq,hc'] at hc
  rw [hb',hd'] at hd
  rw [← hc,a.matrix_frame C L hq hl]
  have hE := (C.frame hm).symm_apply_apply (correction D _ v r hr)
  change _ = _ + L.frame hl ((C.frame hm).symm _)
  rw [hE,hd]
  unfold changed
  abel

end FamilyChart
end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
