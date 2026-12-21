import NonlinearBKNMorphism.Geometry.Vertical.VerticalDescent
import NonlinearBKNMorphism.Geometry.Vertical.AntiMatrix
import NonlinearBKNMorphism.Geometry.Subfibrations.GlobalDolbeault

/-!
# The canonical vertical Dolbeault operator

On an antiholomorphic pair of tangent directions the vertical defect
cancels exactly. The remaining derivative uses only the original
quotient Dolbeault operator, and agrees with the operator on immersed
families from §5.11.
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

universe m n
variable {E : Type m} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type n} [TopologicalSpace M] [ChartedSpace E M]
    (C : ProductChart P W) (A : AlmostConnection P) (D : QuotientDbar P)
    (f : M → X) (σ : ∀ s, P.T10 (f s)) {s : M}

local notation "IE" => 𝓘(ℝ,E)

def projected (s : M) (b : E) : B :=
  bundleD (B := B) (V := V) P.f (f s) (mfderiv IE IX f s b)

omit [IsScalarTower ℝ ℂ W] in
theorem direction_fst (h : f s ∈ C.c.source) (hf : MDifferentiableAt IE IX f s) (b : E) :
    (direction C f s b).1 = mfderiv IC IC C.d (P.f (f s)) (projected (P := P) (B := B) f s b) := by
  let L := ContinuousLinearMap.fst ℝ B W
  have he : L ∘ (C.c ∘ f) =ᶠ[𝓝 s] C.d ∘ (P.f ∘ f) := by
    filter_upwards [hf.continuousAt.eventually (C.c.open_source.mem_nhds h)] with t ht
    exact (C.over _ ht).2
  have eq := he.mfderiv_eq (I := IE) (I' := IB)
  have hs := (C.over _ h).1
  have dg := ((C.chartAt h).mdifferentiableAt (by simp)).comp s hf
  have db := (C.baseAt hs).mdifferentiableAt (by simp)
  have dp := (P.smooth (f s)).mdifferentiableAt (by simp)
  have d : MDifferentiableAt IB IB C.d ((P.f ∘ f) s) := db
  rw [mfderiv_comp s L.differentiableAt.mdifferentiableAt dg,mfderiv_eq_fderiv,L.fderiv,
    mfderiv_comp s d (dp.comp s hf),mfderiv_comp s dp hf] at eq
  rw [base_deriv_real ((C.base_hol hs).mdifferentiableAt two_ne_zero) db]
  exact DFunLike.congr_fun eq b

omit [IsScalarTower ℝ ℂ W] in
theorem direction_snd (h : f s ∈ C.c.source) (hf : MDifferentiableAt IE IX f s) (b : E) :
    (direction C f s b).2 = fiberComponentD B V C.g (f s) (mfderiv IE IX f s b) := by
  let L := ContinuousLinearMap.snd ℝ B W
  have dg := (C.chartAt h).mdifferentiableAt (by simp)
  have eq := mfderiv_comp (f s) L.differentiableAt.mdifferentiableAt dg
  rw [mfderiv_eq_fderiv,L.fderiv] at eq
  unfold direction
  rw [mfderiv_comp s dg hf]
  exact (DFunLike.congr_fun eq _).symm

variable {b q : E}

omit [IsScalarTower ℝ ℂ W] in
/-- The complex structure induced by the Dolbeault operator, expressed
in a product chart which need not be holomorphic on the total space. -/
theorem anti_direction (h : f s ∈ C.c.source) (hf : MDifferentiableAt IE IX f s)
    (hq : mfderiv IE IX f s q = (dolbeaultJ P D).J (f s) (mfderiv IE IX f s b)) :
    (direction C f s q).1 = I • (direction C f s b).1 ∧
      splitC false (direction C f s b).2 (direction C f s q).2 =
        C.field A D false (direction C f s b).1 (C.c (f s)) := by
  have hs := (C.over _ h).1
  have hp : projected (P := P) (B := B) f s q = I • projected (P := P) (B := B) f s b := by
    unfold projected
    rw [hq]
    exact (dolbeaultJ P D).base _ _
  constructor
  · rw [direction_fst C f h hf,direction_fst C f h hf,hp]
    exact map_smul (mfderiv IC IC C.d (P.f (f s))) I _
  · rw [direction_snd C f h hf,direction_snd C f h hf,hq,direction_fst C f h hf]
    unfold ProductChart.field Linearization.coefficient
    rw [C.c.left_inv h,(C.over _ h).2,C.base_left hs]
    exact (Relative.read_anti D C.g (C.cr _ h) _ rfl).symm

omit [IsScalarTower ℝ ℂ W] in
theorem fixedLift_eq (h : f s ∈ C.c.source) (hf : MDifferentiableAt IE IX f s) (v : E) :
    (fun z => C.field A D false (direction C f s v).1 ((C.c (f s)).1,z)) =
      ImmersedFamily.fixedLift D C (f s) (projected (P := P) (B := B) f s v) := by
  funext z
  rw [direction_fst C f h hf]
  have he : baseD C.d.symm (C.c (f s)).1
      (mfderiv IC IC C.d (P.f (f s)) (projected (P := P) (B := B) f s v)) =
        projected (P := P) (B := B) f s v := by
    rw [(C.over _ h).2,C.base_left (C.over _ h).1]
  unfold ProductChart.field Linearization.coefficient
  dsimp only
  rw [he]
  rfl


variable [IsManifold 𝓘(ℝ,B) ∞ S]

/-- The component formula in 2.12, restricted to a pair of real
directions along f which represent an antiholomorphic tangent vector. -/
def canonical (s : M) (b q : E) : W :=
  splitC (V := W) false ((mfderiv IE 𝓘(ℝ,W) (components C f σ) s b : W))
      ((mfderiv IE 𝓘(ℝ,W) (components C f σ) s q : W)) -
    delta true (ImmersedFamily.fixedLift D C (f s) (projected (P := P) (B := B) f s b))
      (C.g (f s)) (components C f σ s)

theorem local_anti (h : f s ∈ C.c.source) (hf : MDifferentiableAt IE IX f s)
    (hq : mfderiv IE IX f s q = (dolbeaultJ P D).J (f s) (mfderiv IE IX f s b))
    {R : B × W → W →L[ℝ] W →L[ℂ] W}
    (hR : ∀ w, R (C.c (f s)) (I • w) = I • R (C.c (f s)) w) :
    splitC false (localDerivative C A D f σ R s b) (localDerivative C A D f σ R s q) =
      canonical C D f σ s b q := by
  obtain ⟨hb,ha⟩ := anti_direction C A D f h hf hq
  have hd := (field_smooth C A D h false (direction C f s b).1).differentiableAt (by simp)
  unfold localDerivative canonical
  refine (splitC_add (V := W) false _ _ _ _).trans ?_
  rw [anti_matrix C A D h hR hb,ha,sub_self,map_zero,_root_.zero_apply,
    zero_sub,← sub_eq_add_neg,verticalPrime_delta hd,fixedLift_eq C A D f h hf]

namespace FiberConnection

variable (L : FiberConnection P W)

/-- In holomorphic coordinates of each fiber, the (0,1) connection matrix vanishes. -/
def FiberDolbeault : Prop :=
  ∀ i x, x ∈ (L.chart i).c.source → ∀ a, L.symbol i ((L.chart i).c x) (I • a) =
    I • L.symbol i ((L.chart i).c x) a

def anti (s : M) (b q : E) : P.T10 (f s) :=
  (2 : ℂ)⁻¹ • (L.covariant A D f σ s b + I • L.covariant A D f σ s q)

/-- The antiholomorphic part in any adapted frame is independent of
the (1,0) lift and of the remaining fiber connection coefficients. -/
theorem anti_frame (hL : L.FiberDolbeault) (i : X) (h : f s ∈ (L.chart i).c.source)
    (hf : MDifferentiableAt IE IX f s)
    (hσ : MDifferentiableAt IE 𝓘(ℝ,W) (components (L.chart i) f σ) s)
    (hq : mfderiv IE IX f s q = (dolbeaultJ P D).J (f s) (mfderiv IE IX f s b)) :
    (L.chart i).frame h (L.anti A D f σ s b q) = canonical (L.chart i) D f σ s b q := by
  unfold anti
  rw [map_smul,map_add,map_smul,L.covariant_frame A D f σ i h hf hσ,
    L.covariant_frame A D f σ i h hf hσ]
  exact local_anti (L.chart i) A D f σ h hf hq (hL _ _ h)


/-- Proposition 2.16 on the actual total space, before integrability. -/
theorem total_anti (hL : L.FiberDolbeault) (Z : ∀ x, P.T10 x)
    (x : X) (i : X) (h : x ∈ (L.chart i).c.source)
    (hZ : MDifferentiableAt IX 𝓘(ℝ,W) (components (L.chart i) id Z) x)
    (v : B × V) :
    (L.chart i).frame h (L.anti (E := B × V) A D id Z x v ((dolbeaultJ P D).J x v)) =
      canonical (E := B × V) (L.chart i) D id Z x v ((dolbeaultJ P D).J x v) := by
  apply L.anti_frame A D id Z hL i h mdifferentiableAt_id hZ
  rw [mfderiv_id]
  rfl

/-- On any pseudoholomorphic section the same local formula is the
pullback Dolbeault derivative. -/
theorem section_anti (hL : L.FiberDolbeault) (u : SmoothSection B V P.f)
    (hu : ∀ s, dbar P u D s = 0)
    (Z : ∀ s, P.T10 (u.map s))
    (s : S) (i : X) (h : u.map s ∈ (L.chart i).c.source)
    (hZ : MDifferentiableAt IB 𝓘(ℝ,W) (components (L.chart i) u.map Z) s)
    (v : B) :
    (L.chart i).frame h (L.anti A D u.map Z s v (I • v)) =
      canonical (L.chart i) D u.map Z s v (I • v) :=
  L.anti_frame A D u.map Z hL i h ((u.smooth s).mdifferentiableAt (by simp)) hZ
    ((dbar_zero_iff_commutes P u D).mp hu s v)

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 M]

/-- On a pseudoholomorphic family this is precisely the already
constructed intrinsic Bott operator. -/
theorem anti_eq_pullDbar (hL : L.FiberDolbeault)
    (F : ImmersedFamily (dolbeaultJ P D) E M)
    (hu : ∀ t v, F.du t (I • v) = (dolbeaultJ P D).J (F.u t) (F.du t v))
    (cover : ∀ x, ∃ C : ProductChart P W, F.u x ∈ C.c.source)
    (Z : ∀ t, P.T10 (F.u t)) (i : X) (h : F.u s ∈ (L.chart i).c.source)
    (hd : MDifferentiableAt IE 𝓘(ℝ,W) (F.readAlong (L.chart i) Z) s) (v : E) :
    L.anti A D F.u Z s v (I • v) = F.pullDbar cover Z s v := by
  rw [F.pullDbar_eq (L.chart i) cover hu h hd]
  apply ((L.chart i).frame h).injective
  have hf := (F.smooth s).mdifferentiableAt (by simp)
  rw [L.anti_frame A D F.u Z hL i h hf hd (hu s v)]
  unfold ImmersedFamily.chartDbar
  dsimp only
  rw [LinearEquiv.apply_symm_apply]
  have hp : projected (P := P) (B := B) F.u s v = F.π s v := F.project _ _
  rw [canonical,hp]
  rfl

end FiberConnection

end NonlinearBKNMorphism.Vertical.Native
