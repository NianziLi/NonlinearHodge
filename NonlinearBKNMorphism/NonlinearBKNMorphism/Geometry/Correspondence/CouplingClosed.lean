import NonlinearBKNMorphism.Geometry.Correspondence.BundleClosed
import NonlinearBKNMorphism.Geometry.Correspondence.VerticalHamiltonian
import NonlinearBKNMorphism.Geometry.Correspondence.AuxiliaryFactors
import NonlinearBKNMorphism.Geometry.Correspondence.CurvatureAction
import NonlinearBKNMorphism.Geometry.Correspondence.CouplingCartan
import NonlinearBKNMorphism.Geometry.Correspondence.BundleBoxClosed

/-!
# The closed two-form of a parallel relative comoment

Extend the fiber form by zero on horizontal vectors and subtract the
comoment of curvature. The resulting form is smooth and closed. No
connectedness of the fiber or previously chosen closed extension is
needed. On the horizontal distribution the correction is identically
zero after adding the curvature potential.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections Bochner SmoothMorphism
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open Coupling.Global Filter Set

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}

variable (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f)
  (M : X → Coupling.TwoForm B)

/-- The coupling form with vanishing corrected horizontal block. -/
def couplingTwo : Subfibrations.TwoForm (B × V) X :=
  connectionTwo g H - Global.total (B × V) P.f M

theorem couplingTwo_eval (x : X) (a b : B × V) :
    val (couplingTwo g H M) x ![a,b] =
      connectionForm g H x a b - M x ![D (B × V) B P.f x a,D (B × V) B P.f x b] :=
  congrArg (fun r : ℝ => connectionForm g H x a b - r)
    (eval_comp (M x) (D (B × V) B P.f x) a b)

theorem couplingTwo_vertical (x : X) (a : B × V) (v : verticalSpace B V P.f x) :
    val (couplingTwo g H M) x ![a,v.val] = connectionForm g H x a v.val := by
  refine (couplingTwo_eval g H M x a v.val).trans (sub_eq_self.mpr ?_)
  exact (M x).map_coord_zero 1 (show D (B × V) B P.f x v.val = 0 from v.property)

theorem couplingTwo_induces :
    Induces g H (fun x => bilinear (val (couplingTwo g H M) x)) where
  alternating x v := by
    change val (couplingTwo g H M) x ![v,v] = 0
    have h := swap_two (val (couplingTwo g H M) x) v v
    linarith
  restricts x a b := (couplingTwo_vertical g H M x a.val b).trans
    ((connectionForm_induces g H).restricts x a b)
  orthogonal x a b := (couplingTwo_vertical g H M x (H.lift x a) b).trans
    ((connectionForm_induces g H).orthogonal x a b)

theorem couplingTwo_horizontal (x : X) (a b : B) :
    val (couplingTwo g H M) x ![H.lift x a,H.lift x b] = -M x ![a,b] := by
  refine (couplingTwo_eval g H M x (H.lift x a) (H.lift x b)).trans ?_
  change connectionForm g H x (H.lift x a) (H.lift x b) -
    M x ![bundleD (B := B) (V := V) P.f x (H.lift x a),
      bundleD (B := B) (V := V) P.f x (H.lift x b)] = _
  rw [H.right,H.right]
  simp only [connectionForm,LinearMap.compl₁₂_apply,verticalProjection_horizontal,map_zero,
    zero_sub]

variable {g H M} {m : FiberComoment B V P.f}

theorem couplingTwo_smooth (rep : m.Represents H M) (law : RelativeLaw g m) :
    Subfibrations.SmoothTwo (couplingTwo g H M) := by
  let _ : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
  let _ := realBaseSmooth B S
  have h₁ : Subfibrations.SmoothTwo (connectionTwo g H) := connectionTwo_smooth g H
  have h₂ : Subfibrations.SmoothTwo (Global.total (B × V) P.f M) :=
    (FiberComoment.smooth_along rep (law.canonical H)).total_smooth P.smooth
  intro n p U ho hp
  exact (h₁ p U ho hp).sub (h₂ p U ho hp)

/-- A smooth inducing two-form with horizontal block minus the curvature
comoment is closed. This statement allows any representative satisfying
the two block equations. -/
theorem closed_of_curvature_block {Ω : Subfibrations.TwoForm (B × V) X}
    (pres : PreservesFiberForm g H) (rep : m.Represents H M) (law : RelativeLaw g m)
    (par : m.Parallel H) (ind : Induces g H (fun x => bilinear (val Ω x)))
    (smooth : Subfibrations.SmoothTwo Ω)
    (block : ∀ x a b, val Ω x ![H.lift x a,H.lift x b] = -M x ![a,b]) :
    Subfibrations.ClosedTwo Ω := by
  let _ : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
  let _ := realBaseSmooth B S
  have law' := (relativeLaw_iff ind).mp law
  have sm := FiberComoment.smooth_along rep law'
  have ham := FiberComoment.curvature_hamiltonian rep law'
  have mix : MixedClosed (B × V) B P.f Ω := pres.mixed_closed ind smooth
  apply closed_of_bundle_boxes P smooth
  intro s d t ht
  let h := d.hamiltonian sm ham
  have ho := d.c.openO.prod d.c.openDf
  have hn := ho.mem_nhds ht
  have hw := ((regularity_plot smooth ho d.c.smooth).1.contDiffAt hn).differentiableAt
    (by simp)
  let π := ContinuousLinearMap.fst ℝ B V
  refine closed_of_curvature_potential π t (plot Ω d.c.p) (d.fields H)
    (Global.potential d.c M) hw (fun a => (h.diff a).differentiableAt hn) ?_ ?_ ?_ ?_
    (fun a b => h.ham a b t ht) ?_
  · intro a
    exact (ho.eventually_mem ht).mono fun _ hy => d.fields_proj hy H a
  · intro a
    filter_upwards [hn] with y hy v hv
    have hv' : D (B × V) B P.f (d.c.p y) (D (B × V) (B × V) d.c.p y v) = 0 := by
      change v.1 = 0 at hv
      rw [d.c.projection_derivative P.smooth y hy,hv,map_zero]
    rw [plot_eval,d.fields_lift hy H]
    exact ind.orthogonal _ _ ⟨_,hv'⟩
  · intro a b
    filter_upwards [hn] with y hy
    rw [pairing,plot_eval,d.fields_lift hy H,d.fields_lift hy H]
    exact block _ _ _
  · have vert (v : B × V) (hv : π v = 0) :
        D (B × V) B (P.f ∘ d.c.p) t v = 0 := by
      have h₁ := (d.p_smooth ht).mdifferentiableAt (by simp)
      have h₂ := (P.smooth (d.c.p t)).mdifferentiableAt (by simp)
      have he : D (B × V) B (P.f ∘ d.c.p) t v =
          D (B × V) B P.f (d.c.p t) (D (B × V) (B × V) d.c.p t v) :=
        DFunLike.congr_fun (mfderiv_comp t h₂ h₁) v
      change v.1 = 0 at hv
      rw [he,d.c.projection_derivative P.smooth t ht,hv,map_zero]
    exact fun u v w hv hw => mix d.c.p _ ho d.c.smooth t ht u v w (vert v hv) (vert w hw)
  · intro a b c
    rw [FiberComoment.parallel_derivative rep law' par d ht,
      FiberComoment.parallel_derivative rep law' par d ht,
      FiberComoment.parallel_derivative rep law' par d ht]
    exact FiberComoment.bianchi rep par d.center a b c _ (d.base_mem ht)

/-- The coupling form of a fiber-preserving connection and parallel
comoment is closed, directly from the relative Hamiltonian law. -/
theorem couplingTwo_closed (pres : PreservesFiberForm g H) (rep : m.Represents H M)
    (law : RelativeLaw g m) (par : m.Parallel H) :
    Subfibrations.ClosedTwo (couplingTwo g H M) :=
  closed_of_curvature_block pres rep law par (couplingTwo_induces g H M)
    (couplingTwo_smooth rep law) (couplingTwo_horizontal g H M)

open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
  {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)]
  [∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
  {E ι : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  {c : (x : X) → Presentation g H θ θbar x F (L x) (E x) (ι x)}
  [FiniteDimensional ℝ B]

theorem auxiliary_eq_coupling :
    auxiliaryTwo c = couplingTwo g H (realPotential c) := rfl

theorem CurvatureAction.auxiliary_smooth (ρ : CurvatureAction c m) (law : RelativeLaw g m) :
    Subfibrations.SmoothTwo (auxiliaryTwo c) :=
  couplingTwo_smooth ρ.represents law

/-- For a genuine curvature action the auxiliary form used by the graph
calculation is already the closed coupling form. -/
theorem CurvatureAction.auxiliary_closed (ρ : CurvatureAction c m)
    (pres : PreservesFiberForm g H) (law : RelativeLaw g m) (par : m.Parallel H) :
    Subfibrations.ClosedTwo (auxiliaryTwo c) :=
  couplingTwo_closed pres ρ.represents law par

end NonlinearBKNMorphism.Graphs.Hamiltonian
