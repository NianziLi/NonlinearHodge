import NonlinearBKNMorphism.Geometry.Correspondence.SemiKahlerSection
import NonlinearBKNMorphism.Analysis.Bochner.UnitaryVolume
import Batteries.Tactic.OpenPrivate

/-!
# The penultimate exterior power and the balanced atlas

The coefficient of d(Ω^(n-1)) tested against the j-th constant coordinate
one-form is the sum of the i-th derivatives of the coefficients of
dxⁱ ∧ dxʲ ∧ Ω^(n-1). We use Ω^n to orient the coordinate density, just
as for the exterior degree. These coefficients are evaluated in the
exterior algebra before any inverse metric or divergence is introduced.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Bundle Filter Matrix Set MeasureTheory TopologicalSpace Coupling Coupling.Global
open scoped Manifold Topology ContDiff

universe u v w z

section Power

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S]
    {Ω : Subfibrations.TwoForm B S} (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
    {n : ℕ} {fr : S → Module.Basis (Fin n) ℂ B} (hu : Unitary Ω fr)
    (b : Module.Basis (Fin (2*n)) ℝ B)

local instance powerRealBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance powerRealDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

/-- The alternating product of two coordinate differentials. -/
def coordinatePair (p s : S) (i j : Fin (2*n)) (u v : B) : ℝ :=
  let L := D B B (chartAt B p) s
  b.coord i (L u) * b.coord j (L v) - b.coord i (L v) * b.coord j (L u)

/-- The oriented coefficient of dxⁱ ∧ dxʲ ∧ Ω^(n-1) in base coordinates.
The quotient by Ω^n is the signed scalar multiplying the volume form. -/
def powerComponent (Ω : Subfibrations.TwoForm B S)
    (fr : S → Module.Basis (Fin n) ℂ B) (p : S) (i j : Fin (2*n)) (y : B) : ℝ :=
  let s := (chartAt B p).symm y
  let v := chartVectors b p s
  let vol := wedgeEval v (omegaTop Ω fr s)
  wedgeEval v (exterior (fr s) (coordinatePair b p s i j) *
    exterior (fr s) (fun a d => val Ω s ![a,d]) ^ (n-1)) / vol * |vol|

/-- Coordinate components of the exterior derivative of Ω^(n-1).
Wedging with dxʲ tests the component omitting the j-th vector. -/
def ClosedPowerIn (Ω : Subfibrations.TwoForm B S)
    (fr : S → Module.Basis (Fin n) ℂ B) : Prop :=
  ∀ p y, y ∈ (chartAt B p).target → ∀ j,
    ∑ i, fderiv ℝ (powerComponent b Ω fr p i j) y (b i) = 0

open private forward inverse_basis from NonlinearBKNMorphism.Analysis.Bochner.KahlerBalance

include hu in
theorem coordinate_contraction (p s : S) (hs : s ∈ (chartAt B p).source)
    (i j : Fin (2*n)) :
    contraction (fr s) (coordinatePair b p s i j) =
      ((baseMetric Ω hΩ).skewMatrix b p (chartAt B p s))⁻¹ i j := by
  have eq : forward (B := B) p s = (D B B (chartAt B p) s).toLinearMap := by
    unfold forward
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hs]
    rfl
  rw [Matrix.inv_eq_right_inv (inverse_basis (baseMetric Ω hΩ) b (fr := fr) hu p s hs)]
  simp only [Matrix.of_apply, Fintype.sum_sum_type, realFrame, Sum.elim_inl,
    Sum.elim_inr, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, mul_neg,
    Finset.sum_neg_distrib, eq, contraction, coordinatePair, Finset.sum_add_distrib,
    sub_eq_add_neg]
  rfl

include hu in
/-- The weighted inverse coefficient equals n times the exterior
coefficient. The factor n uses the volume convention Ω^n. -/
theorem weighted_eq_power (hn : 0 < n) (p : S) (y : B) (hy : y ∈ (chartAt B p).target)
    (i j : Fin (2*n)) :
    KahlerMatrix.weighted ((baseMetric Ω hΩ).skewMatrix b p) n.factorial i j y =
      n * powerComponent b Ω fr p i j y := by
  let s := (chartAt B p).symm y
  let g := baseMetric Ω hΩ
  have hs : s ∈ (chartAt B p).source := (chartAt B p).map_target hy
  have he : chartAt B p s = y := (chartAt B p).right_inv hy
  have hp : wedgeEval (chartVectors b p s) (omegaTop Ω fr s) ≠ 0 := by
    rw [← abs_pos, wedge_density hΩ hu]
    exact g.density_pos b n p s hs
  have q : wedgeEval (chartVectors b p s)
      (exterior (fr s) (coordinatePair b p s i j) *
        exterior (fr s) (fun a d => val Ω s ![a,d]) ^ (n - 1)) /
      wedgeEval (chartVectors b p s) (omegaTop Ω fr s) =
      (g.skewMatrix b p y)⁻¹ i j / n := by
    rw [exterior_fundamental hu, wedge_contraction _ hn, map_smul, smul_eq_mul]
    apply (div_eq_iff hp).mpr
    rw [coordinate_contraction hΩ hu b p s hs, he, omegaTop, exterior_fundamental hu]
  have hρ := g.root_density (n := n) b p s hs
  rw [he] at hρ
  unfold powerComponent
  dsimp only
  rw [q, wedge_density hΩ hu, ← hρ]
  unfold KahlerMatrix.weighted
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

include hu in
theorem power_divergence_iff (hn : 0 < n)
    (p : S) (y : B) (hy : y ∈ (chartAt B p).target) (j : Fin (2*n)) :
    ∑ i, fderiv ℝ (KahlerMatrix.weighted ((baseMetric Ω hΩ).skewMatrix b p)
        n.factorial i j) y (b i) = 0 ↔
    ∑ i, fderiv ℝ (powerComponent b Ω fr p i j) y (b i) = 0 := by
  have he (i : Fin (2*n)) :
      KahlerMatrix.weighted ((baseMetric Ω hΩ).skewMatrix b p) n.factorial i j =ᶠ[𝓝 y]
        (n : ℝ) • powerComponent b Ω fr p i j :=
    ((chartAt B p).open_target.eventually_mem hy).mono fun z hz =>
      weighted_eq_power hΩ hu b hn p z hz i j
  have h (i) := (he i).fderiv_eq (𝕜 := ℝ)
  simp_rw [h, fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul,
    ← Finset.mul_sum]
  exact mul_eq_zero_iff_left (show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne')

open private back_eq minusI_apply weighted_inverse contraction_bivector invertible inverse_skew
  from NonlinearBKNMorphism.Analysis.Bochner.KahlerBalance

include hu hΩ in
theorem power_closed_of_kahler (hn : 0 < n) (hd : Subfibrations.ClosedTwo Ω) :
    ClosedPowerIn b Ω fr := by
  have hk := baseMetric_kahler Ω hΩ b hd
  intro p y hy j
  apply (power_divergence_iff hΩ hu b hn p y hy j).mp
  apply KahlerMatrix.divergence_zero (A := (baseMetric Ω hΩ).skewMatrix b p)
    (fun i k => hk.smooth p i k y hy) (invertible (baseMetric Ω hΩ) b (fr := fr) hu p y hy)
    b _ _ (hk.closed p y hy)
  have h := inverse_skew (baseMetric Ω hΩ) b (fr := fr) hu p _ ((chartAt B p).map_target hy)
  rwa [(chartAt B p).right_inv hy] at h

private theorem power_matrix_smooth (p : S) (y : B) (hy : y ∈ (chartAt B p).target)
    (i j : Fin (2*n)) :
    ContDiffAt ℝ 1 (fun z => (baseMetric Ω hΩ).skewMatrix b p z i j) y := by
  have hp := regularity_plot hΩ.1 (chartAt B p).open_target
    (p := (chartAt B p).symm) contMDiffOn_chart_symm
  have h := hp.1.contDiffAt ((chartAt B p).open_target.mem_nhds hy)
  have q := (ContinuousAlternatingMap.apply ℝ B ℝ ![b i,b j]).contDiff.contDiffAt.comp y h
  apply (q.neg.of_le (by simp)).congr_of_eventuallyEq
  filter_upwards [(chartAt B p).open_target.mem_nhds hy] with z hz
  have he := back_eq p _ ((chartAt B p).map_target hz)
  rw [(chartAt B p).right_inv hz] at he
  change (baseMetric Ω hΩ).skewMatrix b p z i j = -(plot Ω (chartAt B p).symm z ![b i,b j])
  simp only [MetricTensor.skewMatrix, LinearMap.BilinForm.toMatrix_apply,
    LinearMap.BilinForm.comp_apply, LinearMap.comp_apply, minusI_apply, map_neg,
    LinearMap.neg_apply, baseMetric_form Ω hΩ, he]
  change _ = -val Ω ((chartAt B p).symm z) (_ ∘ ![b i,b j])
  congr 2
  ext k
  fin_cases k <;> rfl

include hu hΩ in
/-- These exterior coefficients are genuinely differentiable even
though the pointwise unitary basis need not vary continuously. -/
theorem powerComponent_smooth (hn : 0 < n) (p : S) (y : B)
    (hy : y ∈ (chartAt B p).target) (i j : Fin (2*n)) :
    ContDiffAt ℝ 1 (powerComponent b Ω fr p i j) y := by
  have h := KahlerMatrix.smooth_weighted (A := (baseMetric Ω hΩ).skewMatrix b p)
    (power_matrix_smooth hΩ b p y hy)
    (invertible (baseMetric Ω hΩ) b (fr := fr) hu p y hy) n.factorial i j
  apply (h.div_const (n : ℝ)).congr_of_eventuallyEq
  filter_upwards [(chartAt B p).open_target.mem_nhds hy] with z hz
  rw [weighted_eq_power hΩ hu b hn p z hz i j]
  field_simp

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] [T2Space S] [CompactSpace S]

local notation "m₀" => baseMetric Ω hΩ

/-- Build the balanced inverse tensor on the base with its original
metric volume. Closedness is used only for the column equation. -/
def powerBalance (hn : 0 < n) (hc : ClosedPowerIn b Ω fr) :
    Balanced ((m₀).atlas b n) n where
  D i := KahlerMatrix.weighted ((m₀).skewMatrix b (((m₀).cover b n).index i)) n.factorial
  v i s r := forward (B := B) (((m₀).cover b n).index i) s (fr s r)
  w i s r := forward (B := B) (((m₀).cover b n).index i) s (Complex.I • fr s r)
  smooth i j l y hy := KahlerMatrix.smooth_weighted
    (A := (m₀).skewMatrix b (((m₀).cover b n).index i)) (power_matrix_smooth hΩ b _ y hy)
    (invertible m₀ b (fr := fr) hu _ y hy) _ j l
  closed i l y hy :=
    (power_divergence_iff hΩ hu b hn (((m₀).cover b n).index i) y hy l).mpr (hc _ y hy l)
  inverse i s hs M :=
    (weighted_inverse m₀ b (n := n) (((m₀).cover b n).index i) s hs M).trans
      (contraction_bivector m₀ b (fr := fr) hu _ s hs M)

theorem powerFrameCharts (hn : 0 < n) (hc : ClosedPowerIn b Ω fr) :
    Graphs.Hamiltonian.FrameCharts (powerBalance hΩ hu b hn hc) fr := by
  have hf (p s : S) (hs : s ∈ (chartAt B p).source) (v : B) :
      D B B (chartAt B p).symm (chartAt B p s) (forward (B := B) p s v) = v := by
    change (D B B (chartAt B p).symm (chartAt B p s)).toLinearMap _ = v
    rw [← back_eq p s hs]
    exact (trivializationAt B (TangentSpace 𝓘(ℝ,B)) p).symmL_continuousLinearMapAt
      (R := ℝ) hs v
  constructor
  · intro i
    exact contMDiffOn_chart_symm
  · intro i s hs
    let p := ((m₀).cover b n).index i
    have h : s ∈ (chartAt B p).source := hs
    apply (((m₀).inverseDensity b n p).regular s h).congr
    intro y hy
    exact indicator_of_mem hy _
    exact indicator_of_mem h _
  · intro i s hs r
    exact hf (((m₀).cover b n).index i) s hs _
  · intro i s hs r
    exact hf (((m₀).cover b n).index i) s hs _

end Power

section Applications

open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Definition216
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Vanishing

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
  (g : FiberwiseKahlerMetric P) (u : SmoothSection B V P.f)
  (H : RealConnection B V P.f)
  (ωX : Subfibrations.TwoForm (B × V) X)
  [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace S] [BorelSpace S] [CompactSpace S]
  (Ω : Subfibrations.TwoForm B S)
  (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
  (hn : 0 < Module.finrank ℂ B)

open Graphs.Hamiltonian

local instance sectionPowerBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance sectionPowerDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

local notation "vol" => wedgeVolume Ω hΩ
local notation "W" => (fun x => bilinear (Global.val ωX x))
local notation "fr" => unitaryFrame Ω hΩ
local notation "n" => Module.finrank ℂ B

open Global
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [ConnectedSpace Y]
    {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)]
    [∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
    {E ι : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]

include hn in
/-- Corollary 4.19 on a semi-Kähler base. The correction is independent of
the section and the criterion only involves the corrected exterior degree. -/
theorem closed_power_section_correspondence
    (hd : ClosedPowerIn (realReference B) Ω fr)
    (c : (x : X) → Presentation g H θ θbar x F (L x) (E x) (ι x))
    (hs : SmoothConjugateField P θbar)
    (par : ∀ x, LocalParallel c x)
    (ind : Induces g H W) (hf : ∀ x, (c x).Flat) (hg : ∀ x, (c x).Higgs)
    (smooth : Subfibrations.SmoothTwo ωX) (closed : Subfibrations.ClosedTwo ωX)
    (hm : SmoothAlong (V := V) P.f (realPotential c))
    (ham : CurvatureHamiltonian H ωX (realPotential c))
    (A : AlmostConnection P) (D : QuotientDbar P)
    (hA : InducesPartial P H A) (hD : InducesDbar P H D) :
    ∃! η : Subfibrations.TwoForm B S, Subfibrations.SmoothTwo η ∧ Corrected c ωX η ∧
      ∀ u : SmoothSection B V P.f, IsFlat u (totalConnection P H θ θbar hs) ↔
        IsHiggsSection P u D θ ∧ wedgeDegree Ω hΩ
          (sectionForm u W - (fun s a b => Global.val η s ![a,b])) = 0 := by
  simp only [wedgeDegree_eq_degree hΩ hn]
  let m := baseMetric Ω hΩ
  rw [MetricTensor.volume_basis m (Module.finBasis ℝ B) _ (realReference B)]
  have fc := powerFrameCharts hΩ (unitaryFrame_spec Ω hΩ) (realReference B) hn hd
  exact intrinsic_bundle_hodge c hs fc (fun _ => contMDiffOn_chart) par ωX ind hf hg
    smooth closed hm ham A D hA hD hn

end Applications
end NonlinearBKNMorphism.Bochner
