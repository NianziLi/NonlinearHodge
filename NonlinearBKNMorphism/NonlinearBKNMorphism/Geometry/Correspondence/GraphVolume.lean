import NonlinearBKNMorphism.Geometry.Correspondence.NormalOrthogonal
import NonlinearBKNMorphism.Geometry.Correspondence.HamiltonianDirection
import NonlinearBKNMorphism.Geometry.Correspondence.GraphStokes
import NonlinearBKNMorphism.Analysis.Integration.HorizontalVolume

/-!
# The volume on the graph of a morphism

We pull the two closed forms back to the same coordinate patch of the
source. The horizontal lift is the solution of a linear system whose
coefficients are the projection and the vertical contractions of the
sum. In particular the regularity of the lift does not require a smooth
choice of unitary frames or differentiating a pointwise projection.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs

open MeasureTheory Filter Coupling Bochner
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21

namespace GraphVolume

variable {E R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup R] [NormedSpace ℝ R] {k : ℕ}
    (π : E →L[ℝ] R) (e : Module.Basis (Fin k) ℝ (LinearMap.ker π.toLinearMap))

private def values :
    (E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (Fin k → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousAlternatingMap.apply ℝ E ℝ ![(e i).val]

/-- Solve for the prescribed projection and all pairings against the
vertical basis at the same time. -/
def system (Ω : TwoForm E) : E →L[ℝ] R × (Fin k → ℝ) :=
  π.prod ((values π e).comp Ω.curryLeft)

theorem system_apply (Ω : TwoForm E) (u : E) :
    system π e Ω u = (π u, fun i => Ω ![u,(e i).val]) := rfl

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ R]

/-- The system is nonsingular because the vertical block is. -/
theorem invertible (Ω : TwoForm E) (hπ : Function.Surjective π)
    (hd : (verticalMatrix (fun j => (e j).val) Ω).det ≠ 0) :
    (system π e Ω).IsInvertible := by
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (R × (Fin k → ℝ)) := by
    have hr : LinearMap.range π.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr hπ
    rw [← π.toLinearMap.finrank_range_add_finrank_ker, hr,
      Module.finrank_eq_card_basis e, finrank_top, Module.finrank_prod, Module.finrank_pi]
  let A := (system π e Ω).toLinearMap
  have hi : Function.Injective A := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro u hu
    change system π e Ω u = 0 at hu
    rw [system_apply] at hu
    let v : LinearMap.ker π.toLinearMap := ⟨u, congrArg Prod.fst hu⟩
    have hzero : Matrix.vecMul (fun i => e.repr v i)
        (verticalMatrix (fun j => (e j).val) Ω) = 0 := by
      funext j
      have hv := congrArg (fun t => (system π e Ω t.val).2 j) (e.sum_repr v)
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum,
        map_smul, Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hv
      exact hv.trans (congrFun (congrArg Prod.snd hu) j)
    have hv := Matrix.eq_zero_of_vecMul_eq_zero hd hzero
    have he : v = 0 := e.ext_elem_iff.mpr (fun i => by simpa using congrFun hv i)
    exact congrArg Subtype.val he
  exact ⟨(LinearEquiv.ofBijective A ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi⟩).toContinuousLinearEquiv,
    rfl⟩

def lift (Ω : TwoForm E) : R →L[ℝ] E :=
  (system π e Ω).inverse.comp (ContinuousLinearMap.inl ℝ R (Fin k → ℝ))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ R] in
theorem lift_iff (Ω : TwoForm E) (h : (system π e Ω).IsInvertible) (b : R) (u : E) :
    lift π e Ω b = u ↔ π u = b ∧ ∀ j, Ω ![u,(e j).val] = 0 := by
  change (system π e Ω).inverse (b,0) = u ↔ _
  rw [h.inverse_apply_eq, system_apply, eq_comm, Prod.mk.injEq]
  exact and_congr_right fun _ => funext_iff

omit [FiniteDimensional ℝ R] in
theorem lift_regular {Ω : E → TwoForm E} {y : E}
    (h : (system π e (Ω y)).IsInvertible) (hΩ : ContDiffAt ℝ 1 Ω y) :
    ContDiffAt ℝ 1 (fun t => lift π e (Ω t)) y := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let c : TwoForm E →L[ℝ] E →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ) :=
    ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap
  have hc : ContDiffAt ℝ 1 (fun t => (Ω t).curryLeft) y :=
    (show ContDiff ℝ 1 c from ContinuousLinearMap.contDiff _).contDiffAt.comp y hΩ
  have ht := (contDiffAt_const (c := values π e)).clm_comp hc
  have hs : ContDiffAt ℝ 1 (fun t => system π e (Ω t)) y :=
    (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := E) (F := R) (G := Fin k → ℝ) ℝ).toContinuousLinearEquiv.contDiff.contDiffAt.comp y
      ((contDiffAt_const (c := π)).prodMk ht)
  exact (h.contDiffAt_map_inverse.comp y hs).clm_comp
    (contDiffAt_const (c := ContinuousLinearMap.inl ℝ R (Fin k → ℝ)))

omit [FiniteDimensional ℝ E] in
private theorem prod_regular {ι : Type*} (J : Finset ι) {f : ι → E → ℝ} {y : E}
    (hf : ∀ i, ContDiffAt ℝ 1 (f i) y) :
    ContDiffAt ℝ 1 (fun t => ∏ i ∈ J, f i t) y := by
  classical
  induction J using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiffAt_const
  | @insert i s hi ih => simp only [Finset.prod_insert hi]; exact (hf i).mul ih

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ R] in
theorem density_regular {Ω : E → TwoForm E} {y : E}
    (hΩ : ContDiffAt ℝ 1 Ω y)
    (hd : (verticalMatrix (fun j => (e j).val) (Ω y)).det ≠ 0) :
    ContDiffAt ℝ 1 (fun t => Real.sqrt (verticalMatrix (fun j => (e j).val) (Ω t)).det) y := by
  refine ContDiffAt.sqrt ?_ hd
  simp_rw [Matrix.det_apply']
  refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul (prod_regular _ ?_)
  intro j
  exact (ContinuousAlternatingMap.apply ℝ E ℝ ![(e (σ j)).val,(e j).val]).contDiff.contDiffAt.comp
    y hΩ

section Coordinates

open Global

variable {X S : Type*} [MeasurableSpace E] [MeasurableSpace R]
    [TopologicalSpace X] [MeasurableSpace X] [ChartedSpace E X]
    [TopologicalSpace S] [MeasurableSpace S] [ChartedSpace R S]
    {μ : Measure X} {ν : Measure E} {A : VolumeAtlas μ ν}
    {σ : Measure S} {τ : Measure R} {A₀ : VolumeAtlas σ τ}
    {n : ℕ} {g : Balanced A₀ n} {f : X → S}

omit [FiniteDimensional ℝ E] in
theorem reverse_chart (A : VolumeAtlas μ ν) (i : Fin A.count) (x : X)
    (hx : x ∈ (A.patch i).chart.source) (u : E) :
    D E E (A.patch i).chart.symm ((A.patch i).chart x)
      (D E E (A.patch i).chart x u) = u := by
  have hl : (A.patch i).chart.symm ∘ (A.patch i).chart =ᶠ[𝓝 x] id :=
    ((A.patch i).chart.open_source.eventually_mem hx).mono fun _ ht =>
      (A.patch i).chart.left_inv ht
  have he := hl.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,E))
  rw [mfderiv_comp x (A.inverse_diff i _ ((A.patch i).chart.map_source hx))
    (A.chart_diff i x hx), mfderiv_id] at he
  exact DFunLike.congr_fun he u

omit [FiniteDimensional ℝ E] in
theorem forward_chart (A : VolumeAtlas μ ν) (i : Fin A.count) (x : X)
    (hx : x ∈ (A.patch i).chart.source) (b : E) :
    D E E (A.patch i).chart x
      (D E E (A.patch i).chart.symm ((A.patch i).chart x) b) = b := by
  let c := (A.patch i).chart
  have hy := c.map_source hx
  have hr : c ∘ c.symm =ᶠ[𝓝 (c x)] id :=
    (c.open_target.eventually_mem hy).mono fun _ ht => c.right_inv ht
  have hd : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) c (c.symm (c x)) := by
    rw [c.left_inv hx]
    exact A.chart_diff i x hx
  have he := hr.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,E))
  rw [mfderiv_comp _ hd (A.inverse_diff i _ hy), mfderiv_id] at he
  have he' : D E E c (c.symm (c x)) (D E E c.symm (c x) b) = b :=
    DFunLike.congr_fun he b
  rwa [c.left_inv hx] at he'

/-- Geometric compatibility of two volume atlases. The relative density
is fixed by the two Jacobians. Its square is the determinant of the
vertical form in these same coordinates. -/
structure Adapted (A : VolumeAtlas μ ν) (g : Balanced A₀ n) (f : X → S) (k : ℕ)
    (Ω : Fin A.count → E → TwoForm E) (v w : S → Fin n → R) where
  idx : Fin A.count → Fin A₀.count
  π : Fin A.count → E →L[ℝ] R
  e : ∀ i, Module.Basis (Fin k) ℝ (LinearMap.ker (π i).toLinearMap)
  smooth : ∀ i, ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (A.patch i).chart.symm (A.patch i).chart.target
  maps : ∀ i x, x ∈ (A.patch i).chart.source → f x ∈ (A₀.patch (idx i)).chart.source
  projects : ∀ i x, x ∈ (A.patch i).chart.source →
    π i ((A.patch i).chart x) = (A₀.patch (idx i)).chart (f x)
  product_volume : ∀ i x, x ∈ (A.patch i).chart.source →
    ((A₀.patch (idx i)).jac (f x) / (A.patch i).jac x) ^ 2 =
      (verticalMatrix (fun j => (e i j).val) (Ω i ((A.patch i).chart x))).det
  first : ∀ i x, x ∈ (A.patch i).chart.source → ∀ r,
    D R R (A₀.patch (idx i)).chart (f x) (v (f x) r) = g.v (idx i) (f x) r
  second : ∀ i x, x ∈ (A.patch i).chart.source → ∀ r,
    D R R (A₀.patch (idx i)).chart (f x) (w (f x) r) = g.w (idx i) (f x) r

namespace Adapted

variable {Ω : Fin A.count → E → TwoForm E} {v w : S → Fin n → R}
    (J : Adapted A g f k Ω v w)
    (hf : MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,R) f)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ R] in
include hf in
theorem projection (i : Fin A.count) (x : X) (hx : x ∈ (A.patch i).chart.source) (u : E) :
    J.π i (D E E (A.patch i).chart x u) =
      D R R (A₀.patch (J.idx i)).chart (f x) (D E R f x u) := by
  have eq : J.π i ∘ (A.patch i).chart =ᶠ[𝓝 x] (A₀.patch (J.idx i)).chart ∘ f :=
    ((A.patch i).chart.open_source.eventually_mem hx).mono (J.projects i)
  have he := eq.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,R))
  rw [mfderiv_comp _ (J.π i).differentiableAt.mdifferentiableAt (A.chart_diff i x hx),
    mfderiv_eq_fderiv, (J.π i).fderiv,
    mfderiv_comp _ (A₀.chart_diff _ _ (J.maps i x hx)) (hf x)] at he
  exact DFunLike.congr_fun he u

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ R] in
include hf in
theorem vertical (i : Fin A.count) (x : X) (hx : x ∈ (A.patch i).chart.source)
    (j : Fin k) :
    D E R f x (D E E (A.patch i).chart.symm ((A.patch i).chart x) (J.e i j).val) = 0 := by
  let t := D E E (A.patch i).chart.symm ((A.patch i).chart x) (J.e i j).val
  have he := J.projection hf i x hx t
  unfold t at he
  rw [forward_chart A i x hx,
    show J.π i (J.e i j).val = 0 from (J.e i j).property] at he
  rw [← reverse_chart A₀ (J.idx i) (f x) (J.maps i x hx) (D E R f x t),
    ← he, map_zero]

def density (i : Fin A.count) (y : E) : ℝ :=
  Real.sqrt (verticalMatrix (fun j => (J.e i j).val) (Ω i y)).det

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ R] in
theorem ratio (i : Fin A.count) (x : X) (hx : x ∈ (A.patch i).chart.source) :
    J.density i ((A.patch i).chart x) = (A₀.patch (J.idx i)).jac (f x) / (A.patch i).jac x := by
  rw [density, ← J.product_volume i x hx, Real.sqrt_sq (div_pos
    ((A₀.patch _).positive _ (J.maps i x hx)) ((A.patch i).positive _ hx)).le]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ R] in
theorem det_pos (i : Fin A.count) (y : E) (hy : y ∈ (A.patch i).chart.target) :
    0 < (verticalMatrix (fun j => (J.e i j).val) (Ω i y)).det := by
  have hx := (A.patch i).chart.map_target hy
  rw [← (A.patch i).chart.right_inv hy, ← J.product_volume i _ hx]
  exact pow_pos (div_pos ((A₀.patch _).positive _ (J.maps i _ hx)) ((A.patch i).positive _ hx)) 2

variable (H : X → R → E) (hH : ∀ x r, D E R f x (H x r) = r)

include hf hH in
theorem system_invertible (i : Fin A.count) (y : E) (hy : y ∈ (A.patch i).chart.target) :
    (system (J.π i) (J.e i) (Ω i y)).IsInvertible := by
  refine invertible (J.π i) (J.e i) _ ?_ (J.det_pos i y hy).ne'
  let x := (A.patch i).chart.symm y
  have hx : x ∈ (A.patch i).chart.source := (A.patch i).chart.map_target hy
  let c := (A₀.patch (J.idx i)).chart
  intro b
  refine ⟨D E E (A.patch i).chart x (H x (D R R c.symm (c (f x)) b)), ?_⟩
  rw [J.projection hf i x hx, hH]
  exact forward_chart A₀ _ _ (J.maps i x hx) b

variable (ho : ∀ i x, x ∈ (A.patch i).chart.source → ∀ r j,
    Ω i ((A.patch i).chart x)
      ![D E E (A.patch i).chart x (H x r), (J.e i j).val] = 0)

include hf hH ho in
theorem lift_eq (i : Fin A.count) (x : X) (hx : x ∈ (A.patch i).chart.source) (r : R) :
    lift (J.π i) (J.e i) (Ω i ((A.patch i).chart x))
      (D R R (A₀.patch (J.idx i)).chart (f x) r) =
        D E E (A.patch i).chart x (H x r) := by
  rw [lift_iff _ _ _ (J.system_invertible hf H hH i _ ((A.patch i).chart.map_source hx)),
    J.projection hf i x hx, hH]
  exact ⟨rfl, ho i x hx r⟩

/-- Assemble the horizontal columns using only the projected coordinates,
the volume element, the closed two-form and its orthogonal lifts. -/
def ofClosed (hs : ∀ i y, y ∈ (A.patch i).chart.target → ContDiffAt ℝ 1 (Ω i) y)
    (hc : ∀ i y, y ∈ (A.patch i).chart.target → extDeriv (Ω i) y = 0)
    (hf : MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,R) f) (hH : ∀ x r, D E R f x (H x r) = r)
    (ho : ∀ i x, x ∈ (A.patch i).chart.source → ∀ r j,
      Ω i ((A.patch i).chart x)
        ![D E E (A.patch i).chart x (H x r), (J.e i j).val] = 0) :
    LiftedAtlas A g f k (fun x r => H x (v (f x) r)) (fun x r => H x (w (f x) r)) where
  idx := J.idx
  π := J.π
  h i y := lift (J.π i) (J.e i) (Ω i y)
  e := J.e
  ρ := J.density
  Ω := Ω
  maps := J.maps
  projects := J.projects
  jac i x hx := by
    rw [J.ratio i x hx, mul_div_cancel₀ _ ((A.patch i).positive x hx).ne']
  split i y hy b := ((lift_iff _ _ _ (J.system_invertible hf H hH i y hy) b _).mp rfl).1
  lift_smooth i y hy := lift_regular _ _ (J.system_invertible hf H hH i y hy) (hs i y hy)
  density_smooth i y hy := density_regular _ _ (hs i y hy) (J.det_pos i y hy).ne'
  form_diff i y hy := (hs i y hy).differentiableAt one_ne_zero
  positive i y hy := Real.sqrt_pos.mpr (J.det_pos i y hy)
  volume i y hy := Real.sq_sqrt (J.det_pos i y hy).le
  mixed i y hy _ _ _ := by rw [hc i y hy]; rfl
  orthogonal i y hy b := ((lift_iff _ _ _ (J.system_invertible hf H hH i y hy) b _).mp rfl).2
  first i x hx r := by
    rw [← J.first i x hx r]
    exact (J.lift_eq hf H hH ho i x hx _).symm
  second i x hx r := by
    rw [← J.second i x hx r]
    exact (J.lift_eq hf H hH ho i x hx _).symm

end Adapted
end Coordinates

end GraphVolume
universe u v v' w z z'

variable {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
  {Y : Type z} {U : Type z'}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (B × W) Z] [IsManifold 𝓘(ℝ, B × W) ∞ Z]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [TopologicalSpace U] [T2Space U] [SecondCountableTopology U]
  [ChartedSpace W U] [IsManifold 𝓘(ℝ, W) ∞ U]
  {P : ComplexFiberBundleOver B V X S Y}
  {Q : ComplexFiberBundleOver B W Z S U}

namespace SmoothMorphism

open Coupling.Global

variable (F : SmoothMorphism P Q)
    (Ω₁ : Subfibrations.TwoForm (B × V) X) (Ω₂ : Subfibrations.TwoForm (B × W) Z)

/-- The ambient sum pulled back to the actual graph. -/
def graphExtension : Subfibrations.TwoForm (B × V) X :=
  Ω₁ + Subfibrations.pullTwo (B × V) F.map Ω₂

theorem graphExtension_regular (h₁ : Subfibrations.SmoothTwo Ω₁)
    (h₂ : Subfibrations.SmoothTwo Ω₂) (c₁ : Subfibrations.ClosedTwo Ω₁)
    (c₂ : Subfibrations.ClosedTwo Ω₂) :
    Subfibrations.SmoothTwo (F.graphExtension Ω₁ Ω₂) ∧
    Subfibrations.ClosedTwo (F.graphExtension Ω₁ Ω₂) := by
  have hs : Subfibrations.SmoothTwo (Subfibrations.pullTwo (B × V) F.map Ω₂) :=
    Subfibrations.SmoothTwo.pull F.smooth h₂
  have hc : Subfibrations.ClosedTwo (Subfibrations.pullTwo (B × V) F.map Ω₂) :=
    Subfibrations.ClosedTwo.pull F.smooth c₂
  simpa only [graphExtension, one_smul] using
    And.intro (a := Subfibrations.SmoothTwo (Ω₁ + (1 : ℝ) • Subfibrations.pullTwo (B × V) F.map Ω₂))
      (b := Subfibrations.ClosedTwo (Ω₁ + (1 : ℝ) • Subfibrations.pullTwo (B × V) F.map Ω₂))
      (h₁.addScaled hs 1) (c₁.addScaled hc h₁ hs 1)

variable {Ω₁ Ω₂}

local notation "ω₁" => (fun x => Hamiltonian.bilinear (Global.val Ω₁ x))
local notation "ω₂" => (fun z => Hamiltonian.bilinear (Global.val Ω₂ z))

theorem graphExtension_eval (x : X) (a b : B × V) :
    Global.val (F.graphExtension Ω₁ Ω₂) x ![a,b] = F.graphForm ω₁ ω₂ x a b := by
  change Global.val Ω₁ x ![a,b] + Global.val (Subfibrations.pullTwo (B × V) F.map Ω₂) x ![a,b] = _
  rw [val_pull]
  rfl

variable {I : TotalJ P} {K : TotalJ Q} {θ : HiggsTensor P} {η : HiggsTensor Q}
    {H : Horizontal P} {G : Horizontal Q} {metric : GraphMetric P Q I}
    {ζ₁ ζ₂ : S → B →ₗ[ℝ] B →ₗ[ℝ] ℝ}
    {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)] [∀ x, Module ℝ (L x)]
    {M : Z → Type*} [∀ z, LieRing (M z)] [∀ z, LieAlgebra ℂ (M z)] [∀ z, Module ℝ (M z)]
    (hf : F.FiberwiseHolomorphic)
    (d : FactorData I θ H metric.first (firstModel metric)
      (fun x => Hamiltonian.bilinear (Global.val Ω₁ x)) ζ₁ L)
    (e : FactorData K η G metric.second (secondModel metric)
      (fun z => Hamiltonian.bilinear (Global.val Ω₂ z)) ζ₂ M)
    [MeasurableSpace X] [MeasurableSpace (B × V)] [MeasurableSpace B] [MeasurableSpace S]
    [FiniteDimensional ℝ B]
    {μ : Measure X} {ν : Measure (B × V)} {A : VolumeAtlas μ ν}
    {σ : Measure S} {τ : Measure B} {A₀ : VolumeAtlas σ τ}
    {a k : ℕ} {g : Balanced A₀ a} (b : S → Module.Basis (Fin a) ℂ B)

local notation "C" => F.unitaryChart metric hf
local notation "N" => GraphChart.normalLift (F.unitaryChart metric hf) K θ η H G
local notation "Ug" => (fun (x : X) (j : Fin a) => (N) x (b (P.f x) j))
local notation "Vg" => (fun (x : X) (j : Fin a) => (N) x (Complex.I • b (P.f x) j))

variable (J : GraphVolume.Adapted A g P.f k
    (fun i => plot (F.graphExtension Ω₁ Ω₂) (A.patch i).chart.symm) (fun s => b s)
    (fun s j => Complex.I • b s j))
    (h₁ : Subfibrations.SmoothTwo Ω₁) (h₂ : Subfibrations.SmoothTwo Ω₂)
    (c₁ : Subfibrations.ClosedTwo Ω₁) (c₂ : Subfibrations.ClosedTwo Ω₂)

omit [FiniteDimensional ℝ B] in
include d e in
/-- Pullback of graph orthogonality through an adapted chart. The
vertical coordinate vectors are in the kernel by differentiation. -/
theorem graphPlot_orthogonal (i : Fin A.count) (x : X) (hx : x ∈ (A.patch i).chart.source)
    (r : B) (j : Fin k) :
    plot (F.graphExtension Ω₁ Ω₂) (A.patch i).chart.symm ((A.patch i).chart x)
      ![D (B × V) (B × V) (A.patch i).chart x ((N) x r), (J.e i j).val] = 0 := by
  have hv := J.vertical (P.smooth.mdifferentiable (by decide)) i x hx j
  let v : verticalSpace B V P.f x :=
    ⟨D (B × V) (B × V) (A.patch i).chart.symm ((A.patch i).chart x) (J.e i j).val, hv⟩
  rw [plot_eval, (A.patch i).chart.left_inv hx]
  refine (congrArg (fun a : B × V => Global.val (F.graphExtension Ω₁ Ω₂) x ![a,v.val])
    (GraphVolume.reverse_chart A i x hx ((N) x r))).trans ?_
  exact (F.graphExtension_eval (Ω₁ := Ω₁) (Ω₂ := Ω₂) x _ _).trans
    (F.graphForm_orthogonal hf d e x r v)

/-- A balanced horizontal trace for the base directions used in the
morphism criterion. No smoothness of the orthogonal projection or
horizontal density is assumed. -/
def graphBalance (d : FactorData I θ H metric.first (firstModel metric)
      (fun x => Hamiltonian.bilinear (Global.val Ω₁ x)) ζ₁ L)
    (e : FactorData K η G metric.second (secondModel metric)
      (fun z => Hamiltonian.bilinear (Global.val Ω₂ z)) ζ₂ M)
    (J : GraphVolume.Adapted A g P.f k
      (fun i => plot (F.graphExtension Ω₁ Ω₂) (A.patch i).chart.symm) (fun s => b s) (fun s j => Complex.I • b s j))
    (h₁ : Subfibrations.SmoothTwo Ω₁) (h₂ : Subfibrations.SmoothTwo Ω₂)
    (c₁ : Subfibrations.ClosedTwo Ω₁) (c₂ : Subfibrations.ClosedTwo Ω₂) :
    HorizontalBalance A B A₀.dim Ug Vg := by
  have h := F.graphExtension_regular Ω₁ Ω₂ h₁ h₂ c₁ c₂
  have regular (i : Fin A.count) :=
    smooth_closed_plot h.1 h.2 (A.patch i).chart.open_target (J.smooth i)
  exact (J.ofClosed (N)
    (fun i y hy => ((regular i).1.contDiffAt ((A.patch i).chart.open_target.mem_nhds hy)).of_le
      (by simp)) (fun i => (regular i).2) (P.smooth.mdifferentiable (by decide))
    ((C).normalLift_base K θ η H G) (F.graphPlot_orthogonal hf d e b J)).toBalance

/-- The compact flat-to-Higgs argument for an adapted atlas and the
two original comoments. Balance upstairs is constructed in the proof. -/
theorem flat_to_higgs_of_graph_volume [OpensMeasurableSpace X] [BorelSpace (B × V)]
    [Measure.IsAddHaarMeasure ν]
    (p : F.GraphPotentials hf d e b (F.graphBalance hf b d e J h₁ h₂ c₁ c₂))
    (h : F.IsFlat H G) : F.IsHiggs I K θ η :=
  p.flat_to_higgs h

end SmoothMorphism
end NonlinearBKNMorphism.Graphs
