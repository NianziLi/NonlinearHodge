import NonlinearBKNMorphism.Geometry.Vertical.AmbientDbar
import NonlinearBKNMorphism.Geometry.Vertical.OperatorSmooth

/-!
# The antiholomorphic lift in a real product chart

This family is obtained solely from the supplied quotient Dolbeault
operator. Its real linearity, antilinearity and smoothness follow
from the quotient even if representatives are chosen arbitrarily.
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

namespace NonlinearBKNMorphism.Vertical.Native
open Linearization Linearization.Curved

set_option maxHeartbeats 900000

universe u v w z
variable {B V W : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {u : SmoothSection B V P.f}


local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)
local notation "IW" => 𝓘(ℝ,B × W)

variable [IsScalarTower ℝ ℂ W]


open NzLean.ComplexGeometry.AssociatedBundle
open NonlinearHodge.PaperGeometry.LocalDolbeault
open Complex Graphs Subfibrations
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open private Linearization.Curved.complex_smul from NonlinearBKNMorphism.Geometry.Linearization.TensorialSecond
open private Relative.smooth_anti from NonlinearBKNMorphism.Geometry.Subfibrations.DolbeaultCoefficient

variable (C : ProductChart P W) (D : QuotientDbar P) {x : X} {y : B × W}

def liftCoefficient (b : B) (y : B × W) :=
  readCoord (fiberComponentD B V C.g (C.c.symm y))
    (Relative.antiRepresentative D (C.c.symm y) (baseD C.d.symm y.1 b))

omit [IsScalarTower ℝ ℂ W] in
theorem lift_linear (h : y ∈ C.c.target) (b c : B) (r : ℂ) :
    liftCoefficient C D (b+c) y = liftCoefficient C D b y + liftCoefficient C D c y ∧
    liftCoefficient C D (r • c) y = twist false r • liftCoefficient C D c y := by
  let L := reader (fiberComponentD B V C.g (C.c.symm y))
  let R := fun v => Relative.antiRepresentative D (C.c.symm y) (baseD C.d.symm y.1 v)
  let q := (P.T01 (C.c.symm y)).mkQ
  have read (a a' : ComplexTangent B V (C.c.symm y)) (ha : q a = q a') : L a = L a' :=
    read_same _ (P.J _) (P.square _) _ (C.cr _ (C.c.map_target h)) a a'
      ((quotient_eq_iff _ _ _).mp ha)
  change L (R (b+c)) = L (R b) + L (R c) ∧ L (R (r • c)) = twist false r • L (R c)
  rw [← map_add, ← map_smul]
  obtain ⟨h₁,h₂⟩ := C.over _ (C.c.map_target h)
  rw [C.c.right_inv h] at h₂
  have ht : y.1 ∈ C.d.target := h₂.symm ▸ C.d.map_source h₁
  constructor
  · apply read
    unfold R q
    rw [map_add (P.T01 _).mkQ, Relative.antiRepresentative_eq, Relative.antiRepresentative_eq,
      Relative.antiRepresentative_eq,map_add]
    simp
  · apply read
    unfold R q
    rw [map_smul (P.T01 _).mkQ, Relative.antiRepresentative_eq, Relative.antiRepresentative_eq,
      Linearization.Curved.complex_smul _ (C.inv_complex ht)]
    simp [twist]

local instance finiteInput : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

def antiSymbol (y : B × W) : B →L[ℝ] W := by
  classical
  by_cases h : y ∈ C.c.target
  · exact LinearMap.toContinuousLinearMap (𝕜 := ℝ) {
      toFun := fun b => liftCoefficient C D b y
      map_add' := fun b c => (lift_linear C D h b c 1).1
      map_smul' := fun r b => by
        have hb : (r:ℂ) • b = r • b := IsScalarTower.algebraMap_smul ℂ r b
        rw [← hb,(lift_linear C D h b b (r:ℂ)).2]
        have hr : twist false (r:ℂ) = r := Complex.conj_ofReal _
        rw [hr]
        exact IsScalarTower.algebraMap_smul ℂ r _ }
  · exact 0

theorem antiSymbol_eq (h : y ∈ C.c.target) (b : B) :
    antiSymbol C D y b = liftCoefficient C D b y := by
  classical
  unfold antiSymbol
  rw [dite_eq_left h]
  rfl

theorem antiSymbol_I (h : y ∈ C.c.target) (b : B) :
    antiSymbol C D y (I • b) = -(I • antiSymbol C D y b) := by
  rw [antiSymbol_eq C D h,antiSymbol_eq C D h,(lift_linear C D h b b I).2,
    show twist false I = -I from Complex.conj_I,neg_smul]


universe m n
variable {E : Type m} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type n} [TopologicalSpace M] [ChartedSpace E M] (f : M → X) {s : M}
local notation "IE" => 𝓘(ℝ,E)

variable {b q : E}

/-- The complex structure induced by the Dolbeault operator, expressed
in a product chart which need not be holomorphic on the total space. -/
theorem symbol_direction (h : f s ∈ C.c.source) (hf : MDifferentiableAt IE IX f s)
    (hq : mfderiv IE IX f s q = (dolbeaultJ P D).J (f s) (mfderiv IE IX f s b)) :
    (direction C f s q).1 = I • (direction C f s b).1 ∧
      splitC false (direction C f s b).2 (direction C f s q).2 =
        antiSymbol C D (C.c (f s)) (direction C f s b).1 := by
  have hs := (C.over _ h).1
  have hp : projected (P := P) (B := B) f s q = I • projected (P := P) (B := B) f s b := by
    unfold projected
    rw [hq]
    exact (dolbeaultJ P D).base _ _
  constructor
  · rw [direction_fst C f h hf,direction_fst C f h hf,hp]
    exact map_smul (mfderiv IC IC C.d (P.f (f s))) I _
  · rw [antiSymbol_eq C D (C.c.map_source h)]
    rw [direction_snd C f h hf,direction_snd C f h hf,hq,direction_fst C f h hf]
    unfold liftCoefficient
    rw [C.c.left_inv h,(C.over _ h).2,C.base_left hs]
    exact (Relative.read_anti D C.g (C.cr _ h) _ rfl).symm
theorem symbol_fixedLift (h : f s ∈ C.c.source) (hf : MDifferentiableAt IE IX f s) (v : E) :
    (fun z => antiSymbol C D ((C.c (f s)).1,z) (direction C f s v).1) =ᶠ[𝓝 (C.g (f s))]
      ImmersedFamily.fixedLift D C (f s) (projected (P := P) (B := B) f s v) := by
  have d : ContinuousAt (fun z => ((C.c (f s)).1,z)) (C.g (f s)) :=
    continuousAt_const.prodMk continuousAt_id
  filter_upwards [d.eventually (C.c.open_target.mem_nhds (C.c.map_source h))] with z hz
  rw [antiSymbol_eq C D (y := ((C.c (f s)).1,z)) hz,direction_fst C f h hf]
  have he : baseD C.d.symm (C.c (f s)).1
      (mfderiv IC IC C.d (P.f (f s)) (projected (P := P) (B := B) f s v)) =
        projected (P := P) (B := B) f s v := by
    rw [(C.over _ h).2,C.base_left (C.over _ h).1]
  unfold liftCoefficient
  dsimp only
  rw [he]
  rfl

variable [IsManifold 𝓘(ℝ,B) ∞ S]

theorem antiSymbol_smooth (hs : x ∈ C.c.source) : ContDiffAt ℝ ∞ (antiSymbol C D) (C.c x) := by
  refine contDiffAt_clm_of_apply _ _ fun b => ?_
  let a := fun y => baseD C.d.symm (C.d (P.f y)) b
  have h₁ : ContMDiffAt IX IB ∞ (fun y => chartVector ℂ B (P.f x) (P.f y) (a y))
      x := by
    apply smooth_base_input (e := C.d.symm) (d := C.d) _ _ _ _ b
    · exact C.baseAt ((C.over x hs).1)
    · exact C.invBaseAt (C.d.map_source ((C.over x hs).1))
    · filter_upwards [C.d.open_source.mem_nhds ((C.over x hs).1)] with y hy
      exact C.d.left_inv hy
    · filter_upwards [C.d.open_source.mem_nhds ((C.over x hs).1)] with y hy
      exact (C.invBaseAt (C.d.map_source hy)).mdifferentiableAt (by simp)
  have hcr : ∀ᶠ x in 𝓝 x, VerticalCR P C.g x := by
    filter_upwards [C.c.open_source.mem_nhds hs] with x hx
    exact C.cr x hx
  have h₂ := Relative.smooth_anti D (a := a) h₁ (C.fiberAt hs) hcr
  have h₃ := h₂.comp_of_eq (C.invAt (C.c.map_source hs)) (C.c.left_inv hs)
  apply (contMDiffAt_iff_contDiffAt.mp h₃).congr_of_eventuallyEq
  filter_upwards [C.c.open_target.mem_nhds (C.c.map_source hs)] with y hy
  have hv := (C.over _ (C.c.map_target hy)).2
  rw [C.c.right_inv hy] at hv
  rw [antiSymbol_eq C D hy]
  unfold liftCoefficient
  rw [Function.comp_apply]
  unfold a
  rw [← hv]

end NonlinearBKNMorphism.Vertical.Native
