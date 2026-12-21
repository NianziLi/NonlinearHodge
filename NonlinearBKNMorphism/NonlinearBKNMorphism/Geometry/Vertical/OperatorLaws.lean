import NonlinearBKNMorphism.Geometry.Vertical.MovingForms
import NonlinearBKNMorphism.Geometry.Vertical.VerticalDescent
import NonlinearBKNMorphism.Geometry.Vertical.AntiMatrix

/-!
# Connection laws on the actual vertical tangent bundle

The coefficient is linear in the fiber vector and real-linear in
the direction. The Leibniz rule uses ordinary manifold derivatives
of complex scalars along the source.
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

universe m n
variable {E : Type m} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type n} [TopologicalSpace M] [ChartedSpace E M]
    (C : ProductChart P W) (A : AlmostConnection P) (D : QuotientDbar P)
    (f : M → X) (σ : ∀ s, P.T10 (f s)) {s : M}

local notation "IE" => 𝓘(ℝ,E)


omit [NormedSpace ℂ B] [FiniteDimensional ℂ B] [IsScalarTower ℝ ℂ B] in
theorem verticalPrime_linear (F : B × W → W) (x : B × W) :
    ∃ R : W →ₗ[ℂ] W, ∀ a, verticalPrime F x a = R a := by
  let K := (fderiv ℝ F x).comp (ContinuousLinearMap.inr ℝ B W)
  let R := reader K.toLinearMap
  have he (a : W) : verticalPrime F x a = R (holomorphicInclusion a) := by
    change _ = (2 : ℂ)⁻¹ • (K a + I • K (-(I • a)))
    rw [map_neg,smul_neg,← sub_eq_add_neg]
    rfl
  refine ⟨{ toFun := verticalPrime F x
            map_add' := fun a b => by simp only [he,map_add]
            map_smul' := fun r a => by simp only [he,RingHom.id_apply,map_smul] },fun a => rfl⟩

theorem horizontal_linear {y : B × W} (hy : y ∈ C.c.target) (b c : B) (r : ℝ) :
    horizontal C A D (b+c) y = horizontal C A D b y + horizontal C A D c y ∧
    horizontal C A D (r • b) y = r • horizontal C A D b y := by
  unfold horizontal
  constructor
  · rw [(field_linear C A D hy true b c 1).1,(field_linear C A D hy false b c 1).1]
    abel
  · have cv (w : W) : (r : ℂ) • w = r • w := IsScalarTower.algebraMap_smul ℂ r w
    have ht : twist false (r : ℂ) = (r : ℂ) := Complex.conj_ofReal _
    rw [← IsScalarTower.algebraMap_smul ℂ r b]
    change C.field A D true ((r : ℂ) • b) y + C.field A D false ((r : ℂ) • b) y = _
    rw [(field_linear C A D hy true b b r).2,(field_linear C A D hy false b b r).2,
      ht,smul_add]
    exact congrArg₂ (· + ·) (cv _) (cv _)

variable [IsManifold 𝓘(ℝ,B) ∞ S]
variable (R : B × W → W →L[ℝ] W →L[ℂ] W)

omit [IsManifold 𝓘(ℝ,B) ∞ S] in
theorem matrix_linear (x : X) (Z : B × W) (a b : W) (r : ℂ) :
    matrix C A D R x Z (a+b) = matrix C A D R x Z a + matrix C A D R x Z b ∧
    matrix C A D R x Z (r • a) = r • matrix C A D R x Z a := by
  obtain ⟨J,hJ⟩ := verticalPrime_linear (horizontal C A D Z.1) (C.c x)
  unfold matrix coefficient
  simp only [hJ,map_add,map_smul,smul_add,smul_neg]
  exact ⟨by abel,trivial⟩

theorem matrix_direction {x : X} (hx : x ∈ C.c.source) (Z Z' : B × W) (a : W) (r : ℝ) :
    matrix C A D R x (Z+Z') a = matrix C A D R x Z a + matrix C A D R x Z' a ∧
    matrix C A D R x (r • Z) a = r • matrix C A D R x Z a := by
  let F := horizontal C A D
  let y := C.c x
  have d (b : B) : DifferentiableAt ℝ (F b) y :=
    (horizontal_smooth C A D hx _).differentiableAt (by simp)
  have h₁ : F (Z.1+Z'.1) =ᶠ[𝓝 y] fun z => F Z.1 z + F Z'.1 z := by
    filter_upwards [C.c.open_target.eventually_mem (C.c.map_source hx)] with z hz
    exact (horizontal_linear C A D hz Z.1 Z'.1 r).1
  have h₂ : F (r • Z.1) =ᶠ[𝓝 y] fun z => r • F Z.1 z := by
    filter_upwards [C.c.open_target.eventually_mem (C.c.map_source hx)] with z hz
    exact (horizontal_linear C A D hz Z.1 Z'.1 r).2
  have ea : verticalPrime (F (Z.1 + Z'.1)) y a =
      verticalPrime (F Z.1) y a + verticalPrime (F Z'.1) y a := by
    unfold verticalPrime
    rw [h₁.fderiv_eq,fderiv_fun_add (d _) (d _)]
    exact splitC_add true _ _ _ _
  have er : verticalPrime (F (r • Z.1)) y a = r • verticalPrime (F Z.1) y a := by
    unfold verticalPrime
    rw [h₂.fderiv_eq,show fderiv ℝ (fun z => r • F Z.1 z) y = _ from
      ((d Z.1).hasFDerivAt.const_smul r).fderiv]
    exact splitC_map (r • (LinearMap.id : W →ₗ[ℂ] W)) true _ _
  unfold F y at ea er h₁ h₂
  unfold matrix coefficient
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,ea,er,h₁.eq_of_nhds,
    h₂.eq_of_nhds,add_sub_add_comm,← smul_sub,map_smul,map_add,_root_.smul_apply,
    _root_.add_apply,smul_add,smul_neg]
  exact ⟨by abel,trivial⟩


omit [IsManifold 𝓘(ℝ,B) ∞ S] in
theorem mder_smul {a : M → ℂ} {w : M → W}
    (ha : MDifferentiableAt IE 𝓘(ℝ,ℂ) a s)
    (hw : MDifferentiableAt IE 𝓘(ℝ,W) w s) (b : E) :
    mder (fun t => a t • w t) s b = a s • mder w s b + mder a s b • w s := by
  let L := ContinuousLinearMap.lsmul ℝ ℂ (E := W)
  have hL : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,W →L[ℝ] W) L (a s) :=
    L.differentiableAt.mdifferentiableAt
  have e := mfderiv_comp s hL ha
  rw [mfderiv_eq_fderiv,L.fderiv] at e
  have h : mder (L ∘ a) s b = L (mder a s b) := DFunLike.congr_fun e b
  have r := mder_apply (hL.comp s ha) hw b
  rw [h] at r
  exact r

namespace FiberConnection

variable (L : FiberConnection P W)

theorem direction_linear (s : M) (b c : E) (r : ℝ) :
    L.covariant A D f σ s (b+c) = L.covariant A D f σ s b + L.covariant A D f σ s c ∧
    L.covariant A D f σ s (r • b) = r • L.covariant A D f σ s b := by
  let i := f s
  let C := L.chart i
  let j := (C.frame (L.mem i)).symm
  let a := components C f σ s
  let d : E →L[ℝ] W := mfderiv IE 𝓘(ℝ,W) (components C f σ) s
  let d' : E →L[ℝ] B × W := mfderiv IE IW (C.c ∘ f) s
  let M := fun v => matrix C A D (L.symbol i) i (d' v) a
  let t := fun v => d v + M v
  have e (v : E) : L.covariant A D f σ s v = j (t v) := rfl
  have h₁ : M (b+c) = M b + M c := by
    unfold M
    rw [map_add]
    exact (matrix_direction C A D _ (L.mem i) (d' b) (d' c) a r).1
  have h₂ : M (r • b) = r • M b := by
    unfold M
    rw [map_smul]
    exact (matrix_direction C A D _ (L.mem i) (d' b) (d' c) a r).2
  constructor
  · rw [e,e,e,← map_add]
    unfold t
    rw [h₁,map_add d,add_add_add_comm]
  · rw [e,e]
    unfold t
    rw [h₂,map_smul,← smul_add]
    have cv (w : W) : (r : ℂ) • w = r • w := IsScalarTower.algebraMap_smul ℂ r w
    rw [← cv,map_smul]
    exact IsScalarTower.algebraMap_smul ℂ r _

theorem field_add (τ : ∀ t, P.T10 (f t))
    (i : X) (h : f s ∈ (L.chart i).c.source)
    (hf : MDifferentiableAt IE IX f s)
    (hσ : MDifferentiableAt IE 𝓘(ℝ,W) (components (L.chart i) f σ) s)
    (hτ : MDifferentiableAt IE 𝓘(ℝ,W) (components (L.chart i) f τ) s) (b : E) :
    L.covariant A D f (fun t => σ t + τ t) s b =
      L.covariant A D f σ s b + L.covariant A D f τ s b := by
  let C := L.chart i
  have eq : components C f (fun t => σ t + τ t) = components C f σ + components C f τ := by
    funext t
    exact map_add (reader (fiberComponentD B V C.g (f t))) _ _
  have hsum : MDifferentiableAt IE 𝓘(ℝ,W) (components C f (fun t => σ t + τ t)) s := by
    rw [eq]
    exact hσ.add hτ
  apply (C.frame h).injective
  rw [map_add,L.covariant_frame A D f _ i h hf hsum,
    L.covariant_frame A D f σ i h hf hσ,L.covariant_frame A D f τ i h hf hτ]
  let K := matrix C A D (L.symbol i) (f s) (direction C f s b)
  let a := components C f σ
  let c := components C f τ
  have de : mder (a+c) s b = mder a s b + mder c s b :=
    DFunLike.congr_fun (mfderiv_add hσ hτ) b
  have hm : K (a s+c s) = K (a s) + K (c s) := (matrix_linear C A D _ _ _ _ _ 1).1
  unfold localDerivative
  unfold C at eq
  rw [eq]
  change mder (a+c) s b + K (a s+c s) =
    mder a s b + K (a s) + (mder c s b + K (c s))
  rw [de,hm,add_add_add_comm]

theorem leibniz (a : M → ℂ)
    (i : X) (h : f s ∈ (L.chart i).c.source)
    (hf : MDifferentiableAt IE IX f s)
    (hσ : MDifferentiableAt IE 𝓘(ℝ,W) (components (L.chart i) f σ) s)
    (ha : MDifferentiableAt IE 𝓘(ℝ,ℂ) a s) (b : E) :
    L.covariant A D f (fun t => a t • σ t) s b =
      a s • L.covariant A D f σ s b + mder a s b • σ s := by
  let C := L.chart i
  have eq : components C f (fun t => a t • σ t) = fun t => a t • components C f σ t := by
    funext t
    exact map_smul (reader (fiberComponentD B V C.g (f t))) _ _
  have hprod : MDifferentiableAt IE 𝓘(ℝ,W) (components C f (fun t => a t • σ t)) s := by
    rw [eq]
    let K := ContinuousLinearMap.lsmul ℝ ℂ (E := W)
    exact (K.differentiableAt.mdifferentiableAt.comp s ha).clm_apply hσ
  apply (C.frame h).injective
  rw [map_add,map_smul,map_smul,L.covariant_frame A D f _ i h hf hprod,
    L.covariant_frame A D f σ i h hf hσ]
  let K := matrix C A D (L.symbol i) (f s) (direction C f s b)
  let c := components C f σ
  have hm : K (a s • c s) = a s • K (c s) := (matrix_linear C A D _ _ _ _ 0 (a s)).2
  unfold localDerivative
  unfold C at eq
  rw [eq]
  change mder (fun t => a t • c t) s b + K (a s • c s) =
    a s • (mder c s b + K (c s)) + mder a s b • c s
  rw [mder_smul ha hσ,hm,smul_add]
  abel

end FiberConnection

end NonlinearBKNMorphism.Vertical.Native
