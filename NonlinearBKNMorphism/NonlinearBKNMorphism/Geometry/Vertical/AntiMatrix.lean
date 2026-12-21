import NonlinearBKNMorphism.Geometry.Vertical.FieldChange

/-!
# Antiholomorphic part of the connection matrix

Projecting the horizontal derivative commutes with projecting the
vertical slot. This uses the quotient splittings themselves, without
assuming that the horizontal lift is holomorphic in the fiber.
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
open Complex

omit [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] in
theorem anti_sub (a b c d : W) :
    splitC false (a-b) (c-d) = splitC false a c - splitC false b d := by
  simp [splitC, coeff01, smul_add, smul_sub]
  abel

omit [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] in
theorem anti_cancel (a : W) : splitC false a (I • a) = 0 := by
  change (2 : ℂ)⁻¹ • (a + I • I • a) = 0
  rw [smul_smul,I_mul_I,neg_one_smul,add_neg_cancel,smul_zero]

omit [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] in
theorem anti_project (a b : W) : splitC false (a+b) (I • a + (-I) • b) = b := by
  rw [splitC_add,anti_cancel,zero_add]
  change (2 : ℂ)⁻¹ • (b + I • (-I) • b) = b
  rw [smul_smul,mul_neg,I_mul_I,neg_neg,one_smul,← two_smul ℂ,inv_smul_smul₀ (by norm_num)]

omit [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] in
theorem anti_interchange (a b c d : W) :
    splitC false (splitC true a b) (splitC true c d) =
      splitC true (splitC false a c) (splitC false b d) := by
  simp only [splitC, coeff10, coeff01, Bool.false_eq_true,
    ↓reduceIte, smul_add, smul_sub, smul_smul, mul_comm I ((2 : ℂ)⁻¹)]
  abel

omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B] in
theorem verticalPrime_anti {F G R : B × W → W} {y : B × W}
    (hf : DifferentiableAt ℝ F y) (hg : DifferentiableAt ℝ G y)
    (he : ∀ᶠ z in 𝓝 y, splitC false (F z) (G z) = R z) (a : W) :
    splitC false (verticalPrime F y a) (verticalPrime G y a) = verticalPrime R y a := by
  let L := ((2 : ℂ)⁻¹ •
      (ContinuousLinearMap.fst ℂ W W + I • ContinuousLinearMap.snd ℂ W W)).restrictScalars ℝ
  have h : L ∘ (fun z => (F z,G z)) =ᶠ[𝓝 y] R := he
  have e := h.fderiv_eq.symm.trans (L.hasFDerivAt.comp y
    (hf.hasFDerivAt.prodMk hg.hasFDerivAt)).fderiv
  unfold verticalPrime
  rw [anti_interchange,e]
  rfl

omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B] [IsScalarTower ℝ ℂ W] in
theorem verticalPrime_delta {F : B × W → W} {y : B × W}
    (hf : DifferentiableAt ℝ F y) (a : W) :
    verticalPrime F y a = delta true (fun z => F (y.1,z)) y.2 a := by
  have hj := (hasFDerivAt_const (𝕜 := ℝ) y.1 y.2).prodMk (hasFDerivAt_id y.2)
  have hd := hf.hasFDerivAt.comp y.2 hj
  have e : fderiv ℝ (fun z => F (y.1,z)) y.2 = _ := hd.fderiv
  rw [delta,e]
  rfl

variable (C : ProductChart P W) (A : AlmostConnection P) (D : QuotientDbar P)
    {x : X} {y : B × W}

omit [IsScalarTower ℝ ℂ W] in
theorem field_linear (h : y ∈ C.c.target) (p : Bool) (b c : B) (r : ℂ) :
    C.field A D p (b+c) y = C.field A D p b y + C.field A D p c y ∧
    C.field A D p (r • c) y = twist p r • C.field A D p c y := by
  obtain ⟨h₁,h₂⟩ := C.over _ (C.c.map_target h)
  rw [C.c.right_inv h] at h₂
  have ht : y.1 ∈ C.d.target := h₂.symm ▸ C.d.map_source h₁
  exact coefficient_linear A D (C.cr _ (C.c.map_target h)) (C.inv_complex ht) p b c r

omit [IsScalarTower ℝ ℂ W] in
theorem anti_horizontal (h : y ∈ C.c.target) (b : B) :
    splitC false (horizontal C A D b y) (horizontal C A D (I • b) y) =
      C.field A D false b y := by
  unfold horizontal
  rw [(field_linear C A D h true b b I).2,(field_linear C A D h false b b I).2]
  have ht : twist false I = -I := Complex.conj_I
  rw [ht]
  exact anti_project _ _

variable [IsManifold 𝓘(ℝ,B) ∞ S]

theorem anti_matrix (h : x ∈ C.c.source)
    {L : B × W → W →L[ℝ] W →L[ℂ] W}
    (hL : ∀ w, L (C.c x) (I • w) = I • L (C.c x) w)
    {Z Z' : B × W} (hb : Z'.1 = I • Z.1) (a : W) :
    splitC false (matrix C A D L x Z a) (matrix C A D L x Z' a) =
      L (C.c x) (splitC false Z.2 Z'.2 - C.field A D false Z.1 (C.c x)) a -
        verticalPrime (C.field A D false Z.1) (C.c x) a := by
  have he : ∀ᶠ z in 𝓝 (C.c x),
      splitC false (horizontal C A D Z.1 z) (horizontal C A D Z'.1 z) =
        C.field A D false Z.1 z := by
    rw [hb]
    filter_upwards [C.c.open_target.mem_nhds (C.c.map_source h)] with y hy
    exact anti_horizontal C A D hy _
  have hp := verticalPrime_anti
    ((horizontal_smooth C A D h _).differentiableAt (by simp))
    ((horizontal_smooth C A D h _).differentiableAt (by simp)) he a
  have hm (u v : W) :
      splitC false (L (C.c x) u a) (L (C.c x) v a) = L (C.c x) (splitC false u v) a := by
    have cv (w : W) : (2 : ℂ)⁻¹ • w = (2 : ℝ)⁻¹ • w := by
      simpa using IsScalarTower.algebraMap_smul ℂ ((2 : ℝ)⁻¹) w
    simp only [splitC,Bool.false_eq_true,↓reduceIte,coeff01,cv,map_smul,map_add,hL,
      _root_.add_apply,_root_.smul_apply]
  unfold matrix coefficient
  rw [neg_add_eq_sub,neg_add_eq_sub,anti_sub,hp,hm,anti_sub,he.self_of_nhds]

end NonlinearBKNMorphism.Vertical.Native
