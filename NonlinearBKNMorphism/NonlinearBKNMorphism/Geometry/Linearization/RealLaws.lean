import NonlinearBKNMorphism.Geometry.Linearization.RealCovariant

/-!
Covariant derivative laws on the actual pullback of the vertical spaces.
The Leibniz rule uses the manifold differential of the scalar function.
-/

noncomputable section
open Filter VectorField
open scoped Manifold Topology ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Coupling.Global
open NonlinearBKNMorphism.Graphs.Hamiltonian

namespace NonlinearBKNMorphism.Linearization.RealChart

set_option maxHeartbeats 900000

universe u v w
variable {B V : Type u} {X : Type v} {S : Type w}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℝ, B) ∞ S]
    {f : X → S}

local notation "E" => B × V
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IV" => 𝓘(ℝ,V)
variable (u : SmoothSection B V f) (H : RealConnection B V f)

variable (σ ρ : ∀ s, verticalSpace B V f (u.map s)) {s : S}

omit [FiniteDimensional ℝ V] in
private theorem formula (C : Patch B V f) (hs : u.map s ∈ C.c.source) (v : B) :
    C.localDerivative u H σ s v =
      fderiv ℝ (C.components u σ) (C.d s) (C.velocity s v) -
      fderiv ℝ (localLift H C.coords) (C.c (u.map s)) (0,C.components u σ (C.d s)) (C.velocity s v) := by
  have hd := (C.smooth_lift H (C.c.map_source hs)).differentiableAt (by simp)
  have de := fderiv_clm_apply hd (differentiableAt_const (C.velocity s v))
  rw [fderiv_const_apply,ContinuousLinearMap.comp_zero,zero_add] at de
  unfold Patch.localDerivative pullback horizontal
  rw [C.point u hs]
  simp only [Pi.zero_apply,zero_apply,add_zero]
  exact congrArg (fun b : V => fderiv ℝ (C.components u σ) (C.d s) (C.velocity s v) - b)
    (DFunLike.congr_fun de (0,C.components u σ (C.d s)))

theorem derivative_linear (s : S) : IsLinearMap ℝ (derivative u H σ s) := by
  let C := (realCore u H).indexAt s
  have hs : u.map s ∈ C.c.source := (realCore u H).mem_baseSet_at s
  have h (v : B) : C.frame H hs (derivative u H σ s v) = C.localDerivative u H σ s v :=
    (C.frame H hs).apply_symm_apply _
  constructor
  · intro v w
    apply (C.frame H hs).injective
    rw [map_add,h,h,h,formula u H σ C hs,formula u H σ C hs,formula u H σ C hs]
    rw [map_add,map_add,map_add]
    abel
  · intro a v
    apply (C.frame H hs).injective
    rw [map_smul,h,h,formula u H σ C hs,formula u H σ C hs]
    rw [map_smul,map_smul,map_smul,smul_sub]

theorem derivative_add (hσ : VerticalDiffAt u σ s) (hρ : VerticalDiffAt u ρ s) (v : B) :
    derivative u H (σ + ρ) s v = derivative u H σ s v + derivative u H ρ s v := by
  let C := (realCore u H).indexAt s
  have hs : u.map s ∈ C.c.source := (realCore u H).mem_baseSet_at s
  have h (W : ∀ p, verticalSpace B V f (u.map p)) :
      C.frame H hs (derivative u H W s v) = C.localDerivative u H W s v :=
    (C.frame H hs).apply_symm_apply _
  have hc : C.components u (σ + ρ) = C.components u σ + C.components u ρ := by
    funext t
    exact map_add (D E V C.g (u.map (C.d.symm t))) (σ _).val (ρ _).val
  apply (C.frame H hs).injective
  rw [map_add,h,h,h,formula u H _ C hs,formula u H _ C hs,formula u H _ C hs,hc,
    fderiv_add (hσ C hs) (hρ C hs),add_apply,Pi.add_apply]
  have e (a b : V) : ((0:B),a+b) = (0,a) + (0,b) := by simp
  rw [e,map_add,add_apply]
  abel

theorem derivative_smul (g : S → ℝ) (hg : MDifferentiableAt IB 𝓘(ℝ,ℝ) g s)
    (hσ : VerticalDiffAt u σ s) (v : B) :
    derivative u H (fun p => g p • σ p) s v = g s • derivative u H σ s v +
      D B ℝ g s v • σ s := by
  let C := (realCore u H).indexAt s
  have hs : u.map s ∈ C.c.source := (realCore u H).mem_baseSet_at s
  have h (W : ∀ p, verticalSpace B V f (u.map p)) :
      C.frame H hs (derivative u H W s v) = C.localDerivative u H W s v :=
    (C.frame H hs).apply_symm_apply _
  let k := g ∘ C.d.symm
  have hc : C.components u (fun p => g p • σ p) = k • C.components u σ := by
    funext t
    exact map_smul (D E V C.g (u.map (C.d.symm t))) (g (C.d.symm t)) (σ _).val
  have ht := C.in_base u hs
  have hg' : MDifferentiableAt IB 𝓘(ℝ,ℝ) g (C.d.symm (C.d s)) := by rwa [C.d.left_inv ht]
  have hi := (C.base_inverse.contMDiffAt
    (C.d.open_target.mem_nhds (C.d.map_source ht))).mdifferentiableAt (by simp)
  have hk : DifferentiableAt ℝ k (C.d s) :=
    mdifferentiableAt_iff_differentiableAt.mp (hg'.comp _ hi)
  have dk : fderiv ℝ k (C.d s) (C.velocity s v) = D B ℝ g s v := by
    have dd := mfderiv_comp _ hg' hi
    rw [mfderiv_eq_fderiv,C.d.left_inv ht] at dd
    exact (DFunLike.congr_fun dd (C.velocity s v)).trans (congrArg (D B ℝ g s) (C.back_base ht v))
  have e (a : V) : ((0:B), g s • a) = g s • ((0:B),a) := by simp
  have ek : k (C.d s) = g s := congrArg g (C.d.left_inv ht)
  have ew : (k • C.components u σ) (C.d s) = g s • (C.components u σ (C.d s)) :=
    congrArg (fun r : ℝ => r • C.components u σ (C.d s)) ek
  have es : C.frame H hs (σ s) = C.components u σ (C.d s) := (C.components_at u H σ hs).symm
  apply (C.frame H hs).injective
  rw [map_add,map_smul,map_smul,es,h,h,formula u H _ C hs,formula u H _ C hs,hc,
    fderiv_smul hk (hσ C hs),ew,add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,dk,ek,
    e,map_smul,smul_apply,smul_sub]
  abel

end NonlinearBKNMorphism.Linearization.RealChart
