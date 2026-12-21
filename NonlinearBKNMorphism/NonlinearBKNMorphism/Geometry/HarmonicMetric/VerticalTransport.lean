import NonlinearBKNMorphism.Geometry.HarmonicMetric.MetricPreservation
import NonlinearBKNMorphism.Geometry.HarmonicMetric.ConnectionTwo
import NonlinearBKNMorphism.Geometry.HarmonicMetric.ChartHermitian

/-!
# Transport of the vertical Hermitian pairing in a product chart

Cartan's identity gives the variation of the vertical two-form in the
full direction of a horizontal lift.  Fiberwise complex differentiability
then gives the transport equation for both components of the pairing.
-/

noncomputable section
open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open NonlinearBKNMorphism.Sections
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

namespace NonlinearBKNMorphism.HarmonicMetric.VerticalDet

open VectorField Coupling Coupling.Global Graphs.Hamiltonian Graphs.ComplexCoordinates Bochner

universe u v w z
variable {B E : Type u}
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem cartan_vertical {x : B × E} {v : B} {F : B × E → E}
    {W : B × E → TwoForm (B × E)} {g : B × E → E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (dF : DifferentiableAt ℝ F x) (hd : DifferentiableAt ℝ W x)
    (hm : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = W y ![(0,a),(0,b)])
    (ho : ∀ᶠ y in 𝓝 x, ∀ a, W y ![(v,F y),(0,a)] = 0)
    (hc : ∀ a b : E, extDeriv W x ![(v,F x),(0,a),(0,b)] = 0)
    (a b : E) :
    fderiv ℝ (fun y => g y a b) x (v,F x) =
      -g x (fderiv ℝ F x (0,a)) b - g x a (fderiv ℝ F x (0,b)) := by
  let L (y : B × E) := (v,F y)
  let V (z : E) (_ : B × E) := ((0:B),z)
  let K (z : E) := fderiv ℝ F x (0,z)
  have dv (z : E) : DifferentiableAt ℝ (V z) x := differentiableAt_const _
  have hl := (hasFDerivAt_const (𝕜 := ℝ) v x).prodMk dF.hasFDerivAt
  have dl : DifferentiableAt ℝ L x := hl.differentiableAt
  have br (z : E) : lieBracket ℝ L (V z) x = (0,-K z) := by
    have d : fderiv ℝ L x = _ := hl.fderiv
    simp [lieBracket,V,d,K]
  have bv : lieBracket ℝ (V a) (V b) x = 0 := by simp [lieBracket,V]
  have vv (z : E) : pairing W L (V z) =ᶠ[𝓝 x] fun _ => (0:ℝ) :=
    ho.mono fun _ h => h _
  have hz (z : B × E) : W x ![0,z] = 0 := (W x).map_coord_zero 0 rfl
  have hq : (fun y => g y a b) =ᶠ[𝓝 x] pairing W (V a) (V b) :=
    hm.mono fun _ h => h a b
  have eq := cartan_two hd dl (dv a) (dv b)
  have hh : extDeriv W x ![L x,V a x,V b x] = 0 := hc _ _
  rw [hh,(vv a).fderiv_eq,(vv b).fderiv_eq,fderiv_fun_const,
    br,br,bv,hz,swap_two (W x) (0,-K b) (V a x),← hq.fderiv_eq] at eq
  change 0 = fderiv ℝ (fun y => g y a b) x (v,F x) - (0:ℝ) + 0 -
    W x ![(0,-K a),(0,b)] + - W x ![(0,a),(0,-K b)] - 0 at eq
  rw [← hm.self_of_nhds,← hm.self_of_nhds,map_neg,LinearMap.neg_apply,map_neg] at eq
  unfold K at eq
  linarith

variable {X : Type v} {S : Type w} {Y : Type z}
  [FiniteDimensional ℂ B] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}

local notation "IX" => 𝓘(ℝ,B × E)
local instance transportRealManifold : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance transportRealDim : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

/-- The variation of the vertical form for an arbitrary real horizontal field
with constant base component in a product chart. -/
theorem omega_transport (c : ProductChart P E) (g : FiberwiseKahlerMetric P)
    (H : RealConnection B E P.f) (hp : PreservesFiberForm g H)
    {x : B × E} (hx : x ∈ c.c.target) (v : B) (F : B × E → E)
    (dF : DifferentiableAt ℝ F x)
    (lift : ∀ᶠ y in 𝓝 x, ∃ b : B,
      realD (B × E) (B × E) c.c.symm y (v,F y) = H.lift (c.c.symm y) b)
    (a b : E) :
    fderiv ℝ (fun y => MetricChart.omega c g y a b) x (v,F x) =
      -MetricChart.omega c g x (fderiv ℝ F x (0,a)) b -
      MetricChart.omega c g x a (fderiv ℝ F x (0,b)) := by
  have hΩ := connectionTwo_induces g H
  have hs : Subfibrations.SmoothTwo (connectionTwo g H) := connectionTwo_smooth g H
  have hc : Graphs.MixedClosed (B × E) B P.f (connectionTwo g H) := hp.mixed_closed hΩ hs
  have hw := (regularity_plot hs c.c.open_target c.inv).1.contDiffAt
    (c.c.open_target.mem_nhds hx)
  refine cartan_vertical dF (hw.differentiableAt (by simp)) ?_ ?_ ?_ a b
  · filter_upwards [c.c.open_target.eventually_mem hx] with y hy
    intro i j
    rw [plot_eval, MetricChart.omega_eq c g hy]
    exact (hΩ.restricts _ (MetricChart.back c hy i) (MetricChart.back c hy j)).symm
  · filter_upwards [c.c.open_target.eventually_mem hx, lift] with y hy h
    obtain ⟨u,hu⟩ := h
    intro i
    rw [plot_eval]
    change val (connectionTwo g H) (c.c.symm y)
      ![realD (B × E) (B × E) c.c.symm y (v,F y), c.back y i] = 0
    rw [hu]
    exact hΩ.orthogonal _ _ (MetricChart.back c hy i)
  · have d (w : E) : Coupling.Global.D (B × E) B (P.f ∘ c.c.symm) x (0,w) = 0 := by
      have di : MDifferentiableAt IX IX c.c.symm x := (c.invAt hx).mdifferentiableAt (by simp)
      exact (DFunLike.congr_fun (realD_comp x
        ((P.smooth _).mdifferentiableAt (by simp)) di) (0,w)).trans (c.back_vertical hx w)
    intro i j
    exact hc c.c.symm _ c.c.open_target c.inv x hx _ _ _ (d i) (d j)

/-- A fiberwise holomorphic lift preserves the Hermitian pairing.  The
derivative is taken at the given point in the full direction of the lift. -/
theorem pairing_transport (c : ProductChart P E) (g : FiberwiseKahlerMetric P)
    (H : RealConnection B E P.f) (hp : PreservesFiberForm g H)
    {x : B × E} (hx : x ∈ c.c.target) (v : B) (F : B × E → E)
    (dF : DifferentiableAt ℝ F x)
    (lift : ∀ᶠ y in 𝓝 x, ∃ b : B,
      realD (B × E) (B × E) c.c.symm y (v,F y) = H.lift (c.c.symm y) b)
    (dc : DifferentiableAt ℂ (fun z => F (x.1,z)) x.2) (a b : E) :
    let K := fderiv ℂ (fun z => F (x.1,z)) x.2
    fderiv ℝ (fun y => MetricChart.pairing c g y a b) x (v,F x) =
      -MetricChart.pairing c g x (K a) b - MetricChart.pairing c g x a (K b) := by
  intro K
  have hk (e : E) : fderiv ℝ F x (0,e) = K e := by
    have hf := (hasFDerivAt_const (𝕜 := ℝ) x.1 x.2).prodMk (hasFDerivAt_id x.2)
    have he := (dF.hasFDerivAt.comp x.2 hf).fderiv
    change fderiv ℝ (fun z => F (x.1,z)) x.2 = _ at he
    rw [dc.fderiv_restrictScalars ℝ] at he
    exact (DFunLike.congr_fun he e).symm
  have h := omega_transport c g H hp hx v F dF lift a
  have dh := ((MetricChart.pairing_smooth c g hx a b).differentiableAt (by simp)).hasFDerivAt
  apply Complex.ext
  · have he := DFunLike.congr_fun (Complex.reCLM.hasFDerivAt.comp x dh).fderiv (v,F x)
    rw [Complex.sub_re,Complex.neg_re]
    refine he.symm.trans ?_
    change fderiv ℝ (fun y => MetricChart.omega c g y a (Complex.I • b)) x (v,F x) =
      -MetricChart.omega c g x (K a) (Complex.I • b) -
        MetricChart.omega c g x a (Complex.I • K b)
    rw [h,hk,hk,K.map_smul]
  · have he := DFunLike.congr_fun (Complex.imCLM.hasFDerivAt.comp x dh).fderiv (v,F x)
    rw [Complex.sub_im,Complex.neg_im]
    refine he.symm.trans ?_
    change fderiv ℝ (fun y => MetricChart.omega c g y a b) x (v,F x) =
      -MetricChart.omega c g x (K a) b - MetricChart.omega c g x a (K b)
    rw [h,hk,hk]

end NonlinearBKNMorphism.HarmonicMetric.VerticalDet
