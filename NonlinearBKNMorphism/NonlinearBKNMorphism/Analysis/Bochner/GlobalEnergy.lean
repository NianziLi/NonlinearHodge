import NonlinearBKNMorphism.Analysis.Bochner.GreenEnergy
import NonlinearBKNMorphism.Analysis.Integration.CoordinateVolume
import NonlinearBKNMorphism.Analysis.Integration.Vanishing
import NonlinearBKNMorphism.Analysis.Vanishing.Degree
import NonlinearBKNMorphism.Geometry.Correspondence.BundleSection
import NonlinearBKNMorphism.Geometry.Sections.FirstOrderComplexStructure
import Mathlib.Topology.Instances.Matrix

/-!
# Integrated nonlinear BKN and the degree obstruction

A pointwise unitary frame specifies the inverse Hermitian metric. Only
its real and imaginary coefficients in tangent charts need be continuous.
In particular there is no global continuous frame assumption. Contracting
the vertical energy form gives the sum of the two energies, and the
pointwise identity gives their difference. This proves continuity of both
energies. Positive continuous coordinate Jacobians give a locally finite
volume measure with full support.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Bundle Filter TopologicalSpace MeasureTheory
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Definition216
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Vanishing

universe u v w z

section Frames
variable {B S ι : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℝ, B) ∞ S] [Fintype ι]

local notation "TS" => TangentBundle 𝓘(ℝ, B) S

/-- The components of ∑ᵢ aᵢ ⊗ bᵢ in each real tangent chart. -/
def ContinuousContravariant (a b : S → ι → B) : Prop :=
  ∀ (s : S) (α β : B →ₗ[ℝ] ℝ),
    let T (y : S) := (trivializationAt B (TangentSpace 𝓘(ℝ, B)) s).continuousLinearMapAt ℝ y
    ContinuousAt (fun y => ∑ i, α (T y (a y i)) * β (T y (b y i))) s

/-- Expansion of the contraction in a real frame and its dual. -/
theorem expand_pair {κ : Type*} [Fintype κ] (e : Module.Basis κ ℝ B)
    (L R : B →ₗ[ℝ] B) (h : Function.LeftInverse R L)
    (a b : ι → B) (A : B →ₗ[ℝ] B →ₗ[ℝ] ℝ) :
    ∑ i, A (a i) (b i) = ∑ j, ∑ k,
      (∑ i, e.coord j (L (a i)) * e.coord k (L (b i))) * A (R (e j)) (R (e k)) := by
  have he (v : B) : ∑ j, e.coord j (L v) • R (e j) = v := by
    simpa only [Module.Basis.coord_apply, map_sum, map_smul, h v] using
      congrArg R (e.sum_repr (L v))
  calc
    _ = ∑ i, ∑ j, ∑ k, (e.coord j (L (a i)) * e.coord k (L (b i))) *
        A (R (e j)) (R (e k)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs => rw [← he (a i), ← he (b i)]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]

/-- Contract an arbitrary continuous covariant tensor with the inverse
metric or its alternating part. -/
theorem ContinuousContravariant.contract [FiniteDimensional ℝ B]
    {a b : S → ι → B} (h : ContinuousContravariant a b)
    (A : S → B →ₗ[ℝ] B →ₗ[ℝ] ℝ)
    (hA : ∀ (s : S) (p q : S → B), ContinuousAt (fun y => (⟨y,p y⟩ : TS)) s →
      ContinuousAt (fun y => (⟨y,q y⟩ : TS)) s →
      ContinuousAt (fun y => A y (p y) (q y)) s) :
    Continuous (fun y => ∑ i, A y (a y i) (b y i)) := by
  rw [continuous_iff_continuousAt]
  intro s
  let E := trivializationAt B (TangentSpace 𝓘(ℝ, B) : S → Type _) s
  have hs : s ∈ E.baseSet := mem_baseSet_trivializationAt _ _ s
  let e := Module.finBasis ℝ B
  let L (y : S) : B →ₗ[ℝ] B := (E.continuousLinearMapAt ℝ y).toLinearMap
  let R (y : S) : B →ₗ[ℝ] B := (E.symmL ℝ y).toLinearMap
  have hc (v : B) : ContinuousAt (fun y => (⟨y, R y v⟩ : TS)) s := by
    apply (E.continuousAt_symm_prodMk_left (v := v) hs).congr_of_eventuallyEq
    filter_upwards [E.open_baseSet.mem_nhds hs] with y hy
    change (⟨y, E.symmL ℝ y v⟩ : TS) = _
    rw [E.symmL_apply (R := ℝ) hy, E.mk_symm hy]
  have ht : ContinuousAt (fun y => ∑ j, ∑ k,
      (∑ i, e.coord j (L y (a y i)) * e.coord k (L y (b y i))) * A y (R y (e j)) (R y (e k))) s := by
    unfold ContinuousAt
    refine tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ => ?_
    exact (h s (e.coord j) (e.coord k)).mul
      (hA s (fun y => R y (e j)) (fun y => R y (e k)) (hc _) (hc _))
  apply ht.congr_of_eventuallyEq
  filter_upwards [E.open_baseSet.mem_nhds hs] with y hy
  exact expand_pair e (L y) (R y) (E.symmL_continuousLinearMapAt (R := ℝ) hy) _ _ _

variable {n : ℕ} [NormedSpace ℂ B]

/-- The paired real frame defined by a complex basis. -/
def realFrame (e : Module.Basis (Fin n) ℂ B) : Fin n ⊕ Fin n → B :=
  Sum.elim e (fun i => Complex.I • e i)

/-- The two real tensors of the inverse Hermitian metric. These conditions
only involve the base, independently of any bundle, map or connection. -/
structure ContinuousHermitian (fr : S → Module.Basis (Fin n) ℂ B) : Prop where
  metric : ContinuousContravariant (fun s => realFrame (fr s)) (fun s => realFrame (fr s))
  area : ContinuousContravariant (fun s => realFrame (fr s))
    (fun s i => Complex.I • realFrame (fr s) i)

theorem ContinuousHermitian.contraction [FiniteDimensional ℝ B]
    {fr : S → Module.Basis (Fin n) ℂ B} (h : ContinuousHermitian fr)
    (A : S → B →ₗ[ℝ] B →ₗ[ℝ] ℝ) (ha : ∀ s, (A s).IsAlt)
    (hA : ∀ (s : S) (p q : S → B), ContinuousAt (fun y => (⟨y,p y⟩ : TS)) s →
      ContinuousAt (fun y => (⟨y,q y⟩ : TS)) s →
      ContinuousAt (fun y => A y (p y) (q y)) s) :
    Continuous (fun s => Bochner.contraction (fr s) (fun a b => A s a b)) := by
  have e (s : S) (a : B) :
      A s (Complex.I • a) (Complex.I • Complex.I • a) = A s a (Complex.I • a) := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
    exact (ha s).neg _ _
  have H := h.area.contract A hA
  simp only [Fintype.sum_sum_type, realFrame, Sum.elim_inl, Sum.elim_inr,
    e, ← two_mul] at H
  have hc := H.div_const 2
  simpa only [Bochner.contraction, mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] using hc

end Frames

section Metric
variable {B S ι : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℝ, B) ∞ S] [Fintype ι]

local notation "TS" => TangentBundle 𝓘(ℝ, B) S

theorem inverse_matrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : Module.Basis κ ℝ B) (L R : B →ₗ[ℝ] B)
    (hl : Function.LeftInverse R L) (hr : Function.LeftInverse L R)
    (a b : ι → B) (A : B →ₗ[ℝ] B →ₗ[ℝ] ℝ)
    (he : ∀ v, ∑ i, A v (a i) • b i = v) :
    (Matrix.of fun j k => A (R (e j)) (R (e k))) *
      (Matrix.of fun j k => ∑ i, e.coord j (L (a i)) * e.coord k (L (b i))) = 1 := by
  have hc (v w : B) :
      ∑ j, A v (R (e j)) * e.coord j (L w) = A v w := by
    have h := congrArg ((A v).comp R) (e.sum_repr (L w))
    simpa only [map_sum, map_smul, LinearMap.comp_apply, hl w, smul_eq_mul,
      Module.Basis.coord_apply, mul_comm] using h
  ext j k
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hc]
  have h := congrArg ((e.coord k).comp L) (he (R (e j)))
  simpa only [map_sum, map_smul, LinearMap.comp_apply, hr (e j), smul_eq_mul,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply] using h

/-- In a local real basis the contravariant tensor is the inverse matrix
of the covariant tensor. The inverse depends continuously on its entries. -/
theorem ContinuousContravariant.of_inverse [FiniteDimensional ℝ B]
    (a b : S → ι → B) (A : S → B →ₗ[ℝ] B →ₗ[ℝ] ℝ)
    (he : ∀ s v, ∑ i, A s v (a s i) • b s i = v)
    (hA : ∀ (s : S) (p q : S → B), ContinuousAt (fun y => (⟨y,p y⟩ : TS)) s →
      ContinuousAt (fun y => (⟨y,q y⟩ : TS)) s →
      ContinuousAt (fun y => A y (p y) (q y)) s) :
    ContinuousContravariant a b := by
  intro s α β
  let E := trivializationAt B (TangentSpace 𝓘(ℝ, B) : S → Type _) s
  have hs : s ∈ E.baseSet := mem_baseSet_trivializationAt _ _ s
  let e := Module.finBasis ℝ B
  let L (y : S) : B →ₗ[ℝ] B := (E.continuousLinearMapAt ℝ y).toLinearMap
  let R (y : S) : B →ₗ[ℝ] B := (E.symmL ℝ y).toLinearMap
  have hc (v : B) : ContinuousAt (fun y => (⟨y, R y v⟩ : TS)) s := by
    apply (E.continuousAt_symm_prodMk_left (v := v) hs).congr_of_eventuallyEq
    filter_upwards [E.open_baseSet.mem_nhds hs] with y hy
    change (⟨y, E.symmL ℝ y v⟩ : TS) = _
    rw [E.symmL_apply (R := ℝ) hy, E.mk_symm hy]
  let G (y : S) := Matrix.of fun j k => A y (R y (e j)) (R y (e k))
  let M (y : S) := Matrix.of fun j k => ∑ i, e.coord j (L y (a y i)) * e.coord k (L y (b y i))
  have hG : ContinuousAt G s := by
    apply continuousAt_pi.mpr
    intro j
    apply continuousAt_pi.mpr
    intro k
    exact hA s (fun y => R y (e j)) (fun y => R y (e k)) (hc _) (hc _)
  have hm (y : S) (hy : y ∈ E.baseSet) : G y * M y = 1 :=
    inverse_matrix e (L y) (R y) (E.symmL_continuousLinearMapAt (R := ℝ) hy)
      (E.continuousLinearMapAt_symmL (R := ℝ) hy) _ _ _ (he y)
  have hu := Matrix.isUnit_det_of_right_inverse (hm s hs)
  have hi : ContinuousAt Inv.inv (G s) :=
    continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt hu.unit)
  have hM : ContinuousAt M s := by
    apply (hi.comp hG).congr_of_eventuallyEq
    filter_upwards [E.open_baseSet.mem_nhds hs] with y hy
    exact (Matrix.inv_eq_right_inv (hm y hy)).symm
  have hh : ContinuousAt (fun y => ∑ j, ∑ k, M y j k * (α (e j) * β (e k))) s := by
    unfold ContinuousAt
    refine tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ => ?_
    exact ((continuous_apply_apply j k).continuousAt.comp hM).mul continuousAt_const
  apply hh.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro y
  exact expand_pair e LinearMap.id LinearMap.id (fun _ => rfl)
    (fun i => L y (a y i)) (fun i => L y (b y i)) (α.smulRight β)

variable {n : ℕ} [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]

theorem unitary_expansion (e : Module.Basis (Fin n) ℂ B)
    (g : B →ₗ[ℝ] B →ₗ[ℝ] ℝ)
    (hg : ∀ i j, g (realFrame e i) (realFrame e j) = if i = j then 1 else 0)
    (v : B) : ∑ i, g v (realFrame e i) • realFrame e i = v := by
  let F : B →ₗ[ℝ] B :=
    ∑ i, ((g.flip (realFrame e i)).smulRight (realFrame e i))
  have hf (u : B) : F u = ∑ i, g u (realFrame e i) • realFrame e i := by
    simp only [F, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.flip_apply]
  have hgen (i : Fin n ⊕ Fin n) : F (realFrame e i) = realFrame e i := by
    rw [hf]
    simp [hg, ite_smul]
  have split (z : ℂ) (w : B) : z • w = z.re • w + z.im • (Complex.I • w) := by
    calc
      _ = ((z.re : ℂ) + (z.im : ℂ) * Complex.I) • w := by rw [Complex.re_add_im]
      _ = _ := by rw [add_smul, mul_smul, ← IsScalarTower.algebraMap_smul ℂ z.re,
        ← IsScalarTower.algebraMap_smul ℂ z.im]; rfl
  rw [← hf, ← e.sum_repr v, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [split, map_add, map_smul, map_smul]
  exact congrArg₂ (· + ·) (congrArg ((e.repr v i).re • ·) (hgen (.inl i)))
    (congrArg ((e.repr v i).im • ·) (hgen (.inr i)))

/-- Continuity of the original Hermitian metric implies continuity of its
inverse for any pointwise choice of unitary frames. The two tests below
are its real and imaginary parts on arbitrary continuous tangent fields. -/
theorem ContinuousHermitian.of_metric [FiniteDimensional ℂ B]
    {fr : S → Module.Basis (Fin n) ℂ B} (g : S → B →ₗ[ℝ] B →ₗ[ℝ] ℝ)
    (hg : ∀ s i j, g s (realFrame (fr s) i) (realFrame (fr s) j) =
      if i = j then 1 else 0)
    (hc : ∀ (s : S) (p q : S → B), ContinuousAt (fun y => (⟨y,p y⟩ : TS)) s →
      ContinuousAt (fun y => (⟨y,q y⟩ : TS)) s →
      ContinuousAt (fun y => g y (p y) (q y)) s ∧
      ContinuousAt (fun y => g y (Complex.I • p y) (q y)) s) :
    ContinuousHermitian fr := by
  let : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
  let I : B →ₗ[ℝ] B := (Complex.I • (LinearMap.id : B →ₗ[ℂ] B)).restrictScalars ℝ
  constructor
  · exact ContinuousContravariant.of_inverse _ _ g (fun s => unitary_expansion _ _ (hg s))
      (fun s p q hp hq => (hc s p q hp hq).1)
  · apply ContinuousContravariant.of_inverse _ _ (fun s => -((g s).comp I))
    · intro s v
      have h := congrArg I (unitary_expansion _ _ (hg s) (-(Complex.I • v)))
      rw [map_sum, map_neg I] at h
      have e (x : B) : I x = Complex.I • x := rfl
      simp only [map_smul, map_neg, LinearMap.neg_apply] at h
      rw [e (Complex.I • v), smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg] at h
      exact h
    · intro s p q hp hq
      exact (hc s p q hp hq).2.neg

end Metric

section Volume

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
  [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B]
  {μ : Measure S} {ν : Measure B} [Measure.IsAddHaarMeasure ν]

omit [OpensMeasurableSpace S] [BorelSpace B] [Measure.IsAddHaarMeasure ν] in
/-- An integrable weighted cutoff takes a strictly positive value at the
center. Its positive superlevel set gives a finite-measure neighborhood. -/
theorem DensityChart.finiteAt (c : DensityChart μ ν) {s : S} (hs : s ∈ c.chart.source)
    (hj : ContinuousAt c.jac s) : μ.FiniteAtFilter (𝓝 s) := by
  obtain ⟨K, hk, hki, hkr⟩ := exists_compact_subset c.chart.open_target (c.chart.map_source hs)
  obtain ⟨f, hf, hz, hc, -⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := c.chart s)) isOpen_interior.isClosed_compl
    (Set.disjoint_singleton_left.mpr (not_not.mpr hki))
  have hsub : tsupport f ⊆ K := by
    apply closure_minimal _ hk.isClosed
    intro y hy
    by_contra hn
    exact hy (hz (show y ∈ (interior K)ᶜ from fun h => hn (interior_subset h)))
  let r (y : S) := c.jac y * f (c.chart y)
  have hi : Integrable r μ := (c.transfer f f.continuous hc (hsub.trans hkr)).1
  have hp : 0 < r s := by
    simp only [r, hf (Set.mem_singleton _), Pi.one_apply, mul_one]
    exact c.positive s hs
  have hr : ContinuousAt r s := hj.mul (f.continuous.continuousAt.comp (c.chart.continuousAt hs))
  refine ⟨_, ?_, hi.measure_ge_lt_top (half_pos hp)⟩
  exact hr.preimage_mem_nhds (le_mem_nhds (half_lt_self hp))

omit [OpensMeasurableSpace S] [BorelSpace B] [Measure.IsAddHaarMeasure ν] in
theorem VolumeAtlas.locallyFinite [ChartedSpace B S]
    (A : VolumeAtlas μ ν) (hd : ∀ i, ContinuousOn (A.patch i).jac (A.patch i).chart.source) :
    IsLocallyFiniteMeasure μ := by
  constructor
  intro s
  obtain ⟨i,hi⟩ := A.covers s
  exact (A.patch i).finiteAt hi ((hd i).continuousAt ((A.patch i).chart.open_source.mem_nhds hi))

theorem DensityChart.InverseDensity.finiteAt {c : OpenPartialHomeomorph S B}
    (j : DensityChart.InverseDensity μ ν c) {s : S} (hs : s ∈ c.source) :
    μ.FiniteAtFilter (𝓝 s) := by
  apply j.toDensityChart.finiteAt hs
  apply (j.regular.continuousAt (c.open_source.mem_nhds hs)).congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hs] with y hy
  exact Set.indicator_of_mem hy _

theorem locallyFinite_of_jacobians [ChartedSpace B S]
    (J : ∀ s : S, DensityChart.InverseDensity μ ν (chartAt B s)) :
    IsLocallyFiniteMeasure μ :=
  ⟨fun s => (J s).finiteAt (mem_chart_source _ _)⟩

theorem openPos_of_jacobians [ChartedSpace B S]
    (J : ∀ s : S, DensityChart.InverseDensity μ ν (chartAt B s)) :
    μ.IsOpenPosMeasure := by
  constructor
  rintro U ho ⟨s,hs⟩
  exact (J s).toDensityChart.open_ne_zero ho (mem_chart_source B s) hs

end Volume

section Energies
variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z} {n : ℕ}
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
  (W : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ)
  (fr : S → Module.Basis (Fin n) ℂ B)

/-- The real trace of the vertical metric is twice the sum of the
two complex energies. In contrast, the BKN identity gives their difference. -/
theorem real_trace_energy (s : S) (e : Module.Basis (Fin n) ℂ B) :
    ∑ i, verticalEnergyForm u H g s (realFrame e i) (realFrame e i) =
      2 * (partialSq g u H e s + dbarSq g u H e s) := by
  simp only [Fintype.sum_sum_type, realFrame, Sum.elim_inl, Sum.elim_inr, partialSq, dbarSq,
    normSq, verticalEnergyForm, LinearMap.compl₁₂_apply, LinearMap.comp_apply,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [partialReal, dbarReal, map_smul, map_add, map_sub, map_neg, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.sub_apply, smul_eq_mul, P.square]
  have h := g.omegaRel.alternating (u.map s)
  have hal : (g.omegaRel.form (u.map s)).IsAlt := h
  rw [← hal.neg (realDerivative u H s (Complex.I • e i))
    (P.J (u.map s) (realDerivative u H s (Complex.I • e i)))]
  ring

/-- Identification of the holomorphic-section hypothesis in the degree
obstruction with the quotient operator from §2. -/
theorem holomorphicSection_iff_dbar (D : QuotientDbar P) (hD : InducesDbar P H D) :
    HolomorphicSection (P := P) u H ↔ ∀ s, dbar P u D s = 0 := by
  constructor
  · intro hh s
    apply LinearMap.ext
    intro a
    obtain ⟨b,rfl⟩ := baseBar_surjective a
    change dbar P u D s ⟨incl01 b,b,rfl⟩ = 0
    rw [dbar_real P u H D hD, hh, graph10_zero]
  · intro hd s b
    apply graph10_injective P (u.map s)
    rw [← dbar_real P u H D hD, hd s, graph10_zero]
    rfl

theorem holomorphicSection_iff_holomorphic [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    (D : QuotientDbar P) (hD : InducesDbar P H D) (hX : RealizesDbar P D) :
    HolomorphicSection (P := P) u H ↔ MDifferentiable 𝓘(ℂ, B) 𝓘(ℂ, B × V) u.map :=
  (holomorphicSection_iff_dbar u H D hD).trans (dbar_zero_iff_holomorphic P u D hX)

variable [IsManifold 𝓘(ℝ, B) ∞ S]

/-- All four scalar traces in Corollary 3.3 are continuous. -/
theorem continuous_energies (hW : Induces g H W) (hc : ContinuousForm W)
    (hf : ContinuousHermitian fr) :
    Continuous (fun s => partialSq g u H (fr s) s) ∧
    Continuous (fun s => dbarSq g u H (fr s) s) ∧
    Continuous (fun s => contraction (fr s) (sectionForm u W s)) ∧
    Continuous (fun s => contraction (fr s) (horizontalForm u H W s)) := by
  let : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
  have h₁ : Continuous (fun s => contraction (fr s) (sectionForm u W s)) := by
    apply hf.contraction (fun s => (W (u.map s)).compl₁₂ (du u s) (du u s))
      (fun s v => hW.alternating _ _)
    intro s p q hp hq
    exact hc.eval (a := u.map) (r := fun y => du u y (p y)) (q := fun y => du u y (q y))
      ((u.smooth.continuous_tangentMap (by simp)).continuousAt.comp hp)
      ((u.smooth.continuous_tangentMap (by simp)).continuousAt.comp hq)
  have h₂ : Continuous (fun s => contraction (fr s) (horizontalForm u H W s)) := by
    apply hf.contraction (fun s => (W (u.map s)).compl₁₂ (H.lift (u.map s)) (H.lift (u.map s)))
      (fun s v => hW.alternating _ _)
    intro s p q hp hq
    exact hc.eval (continuousAt_lift u H hp) (continuousAt_lift u H hq)
  have h₃ := hf.metric.contract (verticalEnergyForm u H g)
    (fun _ _ _ hp hq => continuousAt_verticalEnergyForm u H g hp hq)
  have h₄ (s : S) : partialSq g u H (fr s) s - dbarSq g u H (fr s) s =
      contraction (fr s) (sectionForm u W s) - contraction (fr s) (horizontalForm u H W s) :=
    (section_pointwise_identity g u H W hW s _).trans (contraction_sub _ _ _)
  refine ⟨?_, ?_, h₁, h₂⟩
  · apply (((h₃.div_const 2).add (h₁.sub h₂)).div_const 2).congr
    intro s
    simp only [Pi.add_apply, Pi.sub_apply, real_trace_energy, ← h₄]
    ring
  · apply (((h₃.div_const 2).sub (h₁.sub h₂)).div_const 2).congr
    intro s
    simp only [Pi.sub_apply, real_trace_energy, ← h₄]
    ring

variable [MeasurableSpace S] [OpensMeasurableSpace S] [CompactSpace S]
  [MeasurableSpace B] [BorelSpace B]
  (μ : Measure S) (ν : Measure B) [Measure.IsAddHaarMeasure ν]
  (J : ∀ s : S, DensityChart.InverseDensity μ ν (chartAt B s))
  (hn : 0 < n) (hf : ContinuousHermitian fr)

include J hn hf in
/-- Corollary 3.3 for the quotient-defined operators. A coordinate
description of the Hermitian volume suffices for all four integrals. -/
theorem globalBKNEnergy (A : AlmostConnection P) (D : QuotientDbar P)
    (hA : InducesPartial P H A) (hD : InducesDbar P H D)
    (hW : Induces g H W) (hc : ContinuousForm W) :
    (∫ s, partialOpSq g u A (fr s) s ∂μ) - (∫ s, dbarOpSq g u D (fr s) s ∂μ) =
      (n : ℝ) * (degree μ fr (sectionForm u W) - degree μ fr (horizontalForm u H W)) := by
  let : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
  let : IsLocallyFiniteMeasure μ := locallyFinite_of_jacobians J
  obtain ⟨hp,hq,hα,hβ⟩ := continuous_energies g u H W fr hW hc hf
  apply nonlinearBKNEnergy g u H W A D μ hA hD hW hn fr _ _ hα hβ
  · simp only [partialOpSq_eq g u H A hA]
    exact hp
  · simp only [dbarOpSq_eq g u H D hD]
    exact hq

include J hn hf in
/-- For the canonical extension no total-space form or regularity
hypothesis on it is needed. The horizontal degree is zero. -/
theorem connectionBKNEnergy (A : AlmostConnection P) (D : QuotientDbar P)
    (hA : InducesPartial P H A) (hD : InducesDbar P H D) :
    (∫ s, partialOpSq g u A (fr s) s ∂μ) - (∫ s, dbarOpSq g u D (fr s) s ∂μ) =
      (n : ℝ) * degree μ fr (sectionForm u (connectionForm g H)) := by
  have h := globalBKNEnergy g u H _ fr μ ν J hn hf A D hA hD
    (connectionForm_induces g H) (continuous_connectionForm g H)
  rw [connectionForm_horizontal] at h
  simpa only [degree, Pi.zero_apply, contraction, Finset.sum_const_zero, zero_div, integral_zero,
    sub_zero] using h

include J hn hf in
/-- The energy formula, equality case and lower bound of Theorem 3.12.
All use the same measure, section and Hermitian metric. -/
theorem global_degree_obstruction (hW : Induces g H W) (hc : ContinuousForm W)
    (hu : HolomorphicSection (P := P) u H) :
    (∫ s, partialSq g u H (fr s) s ∂μ) +
        (∫ s, horizontalTrace (P := P) H W fr (u.map s) ∂μ) =
      (n : ℝ) * degree μ fr (sectionForm u W) ∧
    ((∀ s, 0 ≤ horizontalTrace (P := P) H W fr (u.map s)) →
      0 ≤ degree μ fr (sectionForm u W) ∧
      (degree μ fr (sectionForm u W) = 0 ↔
        IsFlat u H ∧ Set.range u.map ⊆ (horizontalTrace (P := P) H W fr) ⁻¹' {0})) ∧
    ∀ κ : ℝ, (∀ s, κ ≤ horizontalTrace (P := P) H W fr (u.map s)) →
      κ / n * μ.real Set.univ ≤ degree μ fr (sectionForm u W) := by
  let : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
  let : IsLocallyFiniteMeasure μ := locallyFinite_of_jacobians J
  let : μ.IsOpenPosMeasure := openPos_of_jacobians J
  obtain ⟨hp,-,-,hq⟩ := continuous_energies g u H W fr hW hc hf
  have ht : Continuous (fun s => horizontalTrace (P := P) H W fr (u.map s)) := by
    simp only [horizontalTrace_section]
    exact hq
  exact ⟨holomorphic_energy g u H W fr μ hW hn hu hp ht,
    degree_obstruction g u H W fr μ hW hn hu hp ht,
    fun _ h => degree_lower_bound g u H W fr μ hW hn hu hp ht h⟩

open Coupling ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates

variable (A : AlmostConnection P) (D : QuotientDbar P)
    (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (hs : SmoothConjugateField P θbar)
    {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)] [∀ x, Module ℝ (L x)]
    (ζ : S → B →ₗ[ℝ] B →ₗ[ℝ] ℝ)
    (p : Graphs.SmoothMorphism.FactorData (Graphs.inducedJ P H) (Graphs.realHiggs P θ)
      (Graphs.shiftedHorizontal P H θ θbar hs) (Graphs.fiberHermitian P g) (verticalModel g) W ζ L)

local notation "e₀" => (fun s => Graphs.fiberEquiv (verticalModel g (u.map s)))
local notation "C₀" => sectionComponents P u A D θ θbar fr e₀
local notation "d₀" => (fun (s : S) (i : Fin n) => p.dir (u.map s) (fr s i))
local notation "ζ₀" => (fun (s : S) (v w : B) => ζ s v w)

omit [MeasurableSpace S] [OpensMeasurableSpace S] [CompactSpace S] [MeasurableSpace B] [BorelSpace B] in
include hf in
/-- Continuity of the corrected degree density for the original form and
an alternating basic correction, independent of the chosen unitary frame. -/
theorem continuous_corrected_trace (hW : Induces g H W) (hc : ContinuousForm W)
    (ha : ∀ s, (ζ s).IsAlt)
    (hz : ∀ (s : S) (v w : S → B),
      ContinuousAt (fun y => (⟨y,v y⟩ : TangentBundle 𝓘(ℝ, B) S)) s →
      ContinuousAt (fun y => (⟨y,w y⟩ : TangentBundle 𝓘(ℝ, B) S)) s →
      ContinuousAt (fun y => ζ y (v y) (w y)) s) :
    Continuous (fun s => contraction (fr s) (sectionForm u W s - ζ₀ s)) := by
  let : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
  have hk := (continuous_energies g u H W fr hW hc hf).2.2.1
  exact (hk.sub (hf.contraction ζ ha hz)).congr fun s => (contraction_sub _ _ _).symm

include hn hf in
/-- Applying the same trace calculation to Corollary 4.19 removes the
scalar regularity and local finiteness hypotheses. The Hamiltonian paths
and the primitive in the balanced charts are supplied separately. -/
theorem global_section_correspondence [FiniteDimensional ℝ B]
    (hA : InducesPartial P H A) (hD : InducesDbar P H D)
    (hc : ContinuousForm W) (ha : ∀ s, (ζ s).IsAlt)
    (hz : ∀ (s : S) (v w : S → B),
      ContinuousAt (fun y => (⟨y,v y⟩ : TangentBundle 𝓘(ℝ, B) S)) s →
      ContinuousAt (fun y => (⟨y,w y⟩ : TangentBundle 𝓘(ℝ, B) S)) s →
      ContinuousAt (fun y => ζ y (v y) (w y)) s)
    {atlas : VolumeAtlas μ ν} {balanced : Balanced atlas n}
    (hd : ∀ i, ContinuousOn (atlas.patch i).jac (atlas.patch i).chart.source)
    (α : Primitive balanced) (hα : RealizesAlpha C₀ d₀ α) :
    IsFlat u (totalConnection P H θ θbar hs) ↔
      IsHiggsSection P u D θ ∧ degree μ fr (sectionForm u W - ζ₀) = 0 := by
  let : IsLocallyFiniteMeasure μ := atlas.locallyFinite hd
  exact bundle_section_correspondence g u H W A D θ θbar hs ζ p fr μ ν hA hD hn
    (continuous_corrected_trace g u H W fr hf ζ (section_induces g H W θ θbar hs ζ p)
      hc ha hz) α hα

end Energies
end NonlinearBKNMorphism.Bochner
