import NonlinearBKNMorphism.Analysis.ChernLu.TensorGreen
import Batteries.Tactic.OpenPrivate

/-!
# Hermitian volume data and the integrated Chern–Lu identity

Recover the inverse coefficients from the negative matrix of Ω and
the Lee form by evaluating dΩ on unitary pairs. Pullback of the
exterior derivative identifies these evaluations on chart overlaps.
-/

noncomputable section

namespace NonlinearBKNMorphism.ChernLu

open Bochner Filter MeasureTheory Set
open scoped Manifold Topology ContDiff

section Inverse
open Bochner.KahlerMatrix
open private smooth_root smooth_det from NonlinearBKNMorphism.Analysis.Bochner.KahlerBalance

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x : E} {A : E → Matrix ι ι ℝ}

/-- For a nondegenerate skew matrix the volume and inverse satisfy
the differential hypotheses of the Lee-form calculation. -/
theorem InverseFormAt.of_matrix (b : ι → E) {c : ℝ} (hc : 0 < c)
    (ha : ∀ i j, ContDiffAt ℝ 1 (fun y => A y i j) x) (hn : (A x).det ≠ 0)
    (hs : ∀ i j, (A x)⁻¹ i j = -(A x)⁻¹ j i)
    (hw : ∀ i j, A x i j = -A x j i) :
    InverseFormAt b (fun y => c * root A y) (weighted A c) (fun i j y => -A y i j) x := by
  have hd := (smooth_det ha).continuousAt
  have hr := Real.sqrt_pos.2 (abs_pos.2 hn)
  constructor
  · exact mul_pos hc hr
  · exact (contDiffAt_const.mul (smooth_root ha hn)).differentiableAt one_ne_zero
  · exact fun i j => (smooth_weighted ha hn c i j).differentiableAt one_ne_zero
  · exact fun i j => ((ha i j).neg).differentiableAt one_ne_zero
  · intro i j
    simp only [weighted, hs i j, mul_neg]
  · intro i j
    rw [hw i j]
  · filter_upwards [hd.eventually_ne hn] with y hy
    intro i k
    have he := congrArg (fun M : Matrix ι ι ℝ => M i k)
      (Matrix.nonsing_inv_mul (A y) (isUnit_iff_ne_zero.mpr hy))
    simp only [Matrix.mul_apply, Matrix.one_apply] at he
    simp only [weighted, mul_neg, mul_assoc, Finset.sum_neg_distrib, ← Finset.mul_sum, he]
    split <;> simp
  · have he : ∃ d : ℝ, ∀ᶠ y in 𝓝 x, (A y).det = d * |(A y).det| := by
      rcases lt_or_gt_of_ne hn with h|h
      · refine ⟨-1, ?_⟩
        filter_upwards [hd.eventually (gt_mem_nhds h)] with y hy
        simp [abs_of_neg hy]
      · refine ⟨1, ?_⟩
        filter_upwards [hd.eventually (lt_mem_nhds h)] with y hy
        simp [abs_of_pos hy]
    obtain ⟨d,hd⟩ := he
    refine ⟨(-1 : ℝ) ^ Fintype.card ι * d / c ^ 2, ?_⟩
    filter_upwards [hd] with y hy
    change (-A y).det = _ * (c * Real.sqrt |(A y).det|) ^ 2
    rw [Matrix.det_neg, mul_pow, Real.sq_sqrt (abs_nonneg _)]
    conv_lhs => rw [hy]
    field_simp

end Inverse

section Trace

open Coupling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d n : ℕ} (T : E [⋀^Fin 3]→L[ℝ] ℝ)

private def contraction (v w : Fin n → E) : E →L[ℝ] ℝ :=
  ∑ j, (ContinuousAlternatingMap.apply ℝ E ℝ ![v j, w j]).comp T.curryLeft

private theorem triple (Z X Y : E) :
    T.curryLeft Z ![X,Y] = T ![Z,X,Y] := rfl

private theorem contraction_apply (v w : Fin n → E) (Z : E) :
    contraction T v w Z = ∑ j, T ![Z, v j, w j] := by
  rw [contraction, _root_.sum_apply]
  exact Finset.sum_congr rfl fun j _ => triple T Z _ _

variable [FiniteDimensional ℝ E]

private def pairBilin (B : Coupling.TwoForm E) : E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun X := (Graphs.Hamiltonian.bilinear B X).toContinuousLinearMap
    map_add' X Y := by
      ext Z
      exact LinearMap.congr_fun ((Graphs.Hamiltonian.bilinear B).map_add X Y) Z
    map_smul' r X := by
      ext Z
      exact LinearMap.congr_fun ((Graphs.Hamiltonian.bilinear B).map_smul r X) Z }

private theorem chart_lee {x : E} {ζ : E → Coupling.TwoForm E}
    (hζ : DifferentiableAt ℝ ζ x)
    (b : Fin d → E) {W D : Fin d → Fin d → E → ℝ} {r : E → ℝ}
    (v w : Fin n → E) (hW : ∀ j k, W j k =ᶠ[𝓝 x] fun z => ζ z ![b j,b k])
    {jac : ℝ} (hr : 0 < r x) (hd : jac * r x = 1)
    (hi : ∀ M : E →L[ℝ] E →L[ℝ] ℝ,
      jac * (∑ j, ∑ l, D j l x * M (b j) (b l)) =
        ∑ k, (M (v k) (w k) - M (w k) (v k))) (k : Fin d) :
    contraction (extDeriv ζ x) v w (b k) = leeCoeff b r D W x k := by
  let B : Coupling.TwoForm E := (extDeriv ζ x).curryLeft (b k)
  have he := hi (pairBilin B)
  change jac * (∑ j, ∑ l, D j l x * B ![b j,b l]) =
    ∑ m, (B ![v m,w m] - B ![w m,v m]) at he
  have hsk (m : Fin n) := swap_two B (w m) (v m)
  simp only [hsk, sub_neg_eq_add, ← two_mul, ← Finset.mul_sum] at he
  have ev (i j : Fin d) :
      B ![b i,b j] = fderiv ℝ (W j k) x (b i) - fderiv ℝ (W i k) x (b j) +
        fderiv ℝ (W i j) x (b k) := by
    have dW (j : Fin d) :
        (fun z => ζ z ![b k,b j]) =ᶠ[𝓝 x] -(W j k) := by
      filter_upwards [hW j k] with z hz
      exact (swap_two _ _ _).trans (congrArg Neg.neg hz.symm)
    unfold B
    rw [triple, extDeriv_constant_triple x hζ, (dW j).fderiv_eq, (dW i).fderiv_eq,
      (hW i j).fderiv_eq, fderiv_neg, fderiv_neg, neg_apply, neg_apply]
    ring
  simp only [ev] at he
  symm
  unfold leeCoeff lee
  rw [div_eq_iff (by positivity)]
  rw [contraction, _root_.sum_apply]
  change _ = (∑ m, B ![v m,w m]) * (2 * r x)
  rw [← mul_assoc, mul_comm _ 2, ← he, mul_right_comm jac, hd, one_mul]

end Trace

namespace Frame

open Coupling Coupling.Global MetricTensor Bundle
open private forward minusI_apply back_eq weighted_inverse contraction_bivector invertible
  inverse_skew from NonlinearBKNMorphism.Analysis.Bochner.KahlerBalance

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) 1 M]

local instance : IsManifold 𝓘(ℝ,E) ∞ M := Graphs.realBaseSmooth E M
local instance : FiniteDimensional ℝ E := Module.Finite.trans (R := ℝ) ℂ E

variable (Ω : Subfibrations.TwoForm E M)
    (hΩ : Subfibrations.Hermitian (baseComplex E M) Ω)

local notation "dimC" => Module.finrank ℂ E
local notation "realBasis" => Module.finBasis ℝ E
local notation "frameΩ" => unitaryFrame Ω hΩ
local notation "metricΩ" => baseMetric Ω hΩ
local notation "cmat" => MetricTensor.skewMatrix (baseMetric Ω hΩ) (Module.finBasis ℝ E)
local notation "J" => Complex.I

include hΩ in
private theorem plot_smooth (p : M) (y : E) (hy : y ∈ (chartAt E p).target) :
    ContDiffAt ℝ ∞ (plot Ω (chartAt E p).symm) y :=
  (regularity_plot hΩ.1 (chartAt E p).open_target contMDiffOn_chart_symm).1.contDiffAt
    ((chartAt E p).open_target.mem_nhds hy)

private theorem form_germ (p : M) (y : E) (hy : y ∈ (chartAt E p).target)
    (i j : Fin (Module.finrank ℝ E)) :
    (fun z => -cmat p z i j) =ᶠ[𝓝 y]
      fun z => plot Ω (chartAt E p).symm z ![realBasis i,realBasis j] := by
  filter_upwards [(chartAt E p).open_target.mem_nhds hy] with z hz
  have h := back_eq p _ ((chartAt E p).map_target hz)
  rw [(chartAt E p).right_inv hz] at h
  simp only [skewMatrix, LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.comp_apply,
    LinearMap.comp_apply, minusI_apply, map_neg, LinearMap.neg_apply, baseMetric_form, h, neg_neg]
  change _ = val Ω ((chartAt E p).symm z) (_ ∘ ![realBasis i,realBasis j])
  congr 1
  funext k
  fin_cases k <;> rfl

private theorem matrix_regular (p : M) (y : E) (hy : y ∈ (chartAt E p).target)
    (i j : Fin (Module.finrank ℝ E)) :
    ContDiffAt ℝ 1 (fun z => cmat p z i j) y := by
  have h := plot_smooth Ω hΩ p y hy
  have q := (ContinuousAlternatingMap.apply ℝ E ℝ ![realBasis i,realBasis j]).contDiff.contDiffAt.comp y h
  apply (q.neg.of_le (by simp)).congr_of_eventuallyEq
  filter_upwards [form_germ Ω hΩ p y hy i j] with z hz
  exact (neg_neg _).symm.trans (congrArg Neg.neg hz)

private theorem forward_deriv (p s : M) (hs : s ∈ (chartAt E p).source) :
    forward (B := E) p s = (Coupling.Global.D E E (chartAt E p) s).toLinearMap := by
  unfold forward
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hs]
  rfl

include hΩ in
private theorem overlap (p s : M) (hs : s ∈ (chartAt E p).source) (Z X Y : E) :
    extDeriv (plot Ω (chartAt E p).symm) (chartAt E p s)
      ![forward (B := E) p s Z,forward (B := E) p s X,forward (B := E) p s Y] =
      extDeriv (plot Ω (chartAt E s).symm) (chartAt E s s) ![Z,X,Y] := by
  let c := chartAt E s
  let d := chartAt E p
  let P := d ∘ c.symm
  have hc : s ∈ c.source := mem_chart_source _ _
  have h₁ : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm (c s) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hc))
  have h₂ : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ d (c.symm (c s)) := by
    rw [c.left_inv hc]
    exact contMDiffOn_chart.contMDiffAt (d.open_source.mem_nhds hs)
  have hp : ContDiffAt ℝ ∞ P (c s) := (h₂.comp _ h₁).contDiffAt
  have hz : P (c s) = d s := by simp [P, c.left_inv hc]
  have ht : P (c s) ∈ d.target := hz.symm ▸ d.map_source hs
  have he : d.symm ∘ P =ᶠ[𝓝 (c s)] c.symm := by
    have hl : c.symm (c s) ∈ d.source := by rwa [c.left_inv hc]
    filter_upwards [h₁.continuousAt.preimage_mem_nhds (d.open_source.mem_nhds hl)] with z h
    exact d.left_inv h
  have eq : plot Ω c.symm =ᶠ[𝓝 (c s)]
      fun y => (plot Ω d.symm (P y)).compContinuousLinearMap (fderiv ℝ P y) := by
    filter_upwards [he.eventuallyEq_nhds, hp.continuousAt.preimage_mem_nhds
      (d.open_target.mem_nhds ht), (hp.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually
        (by simp)] with y hy hy' hdy
    have hd : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) d.symm (P y) :=
      (contMDiffOn_chart_symm.contMDiffAt (d.open_target.mem_nhds hy')).mdifferentiableAt (n := ∞) (by simp)
    rw [← plot_comp Ω hd (hdy.differentiableAt one_ne_zero)]
    have hv : Coupling.Global.D E E (d.symm ∘ P) y = Coupling.Global.D E E c.symm y :=
      hy.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,E))
    change (val Ω (c.symm y)).compContinuousLinearMap _ =
      (val Ω ((d.symm ∘ P) y)).compContinuousLinearMap _
    rw [hy.self_of_nhds, hv]
  have hd : DifferentiableAt ℝ (plot Ω d.symm) (P (c s)) :=
    (plot_smooth Ω hΩ p _ ht).differentiableAt (by simp)
  have ht' (U : E) : fderiv ℝ P (c s) U = forward (B := E) p s U := by
    classical
    rw [forward_deriv p s hs]
    change _ = mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) d s U
    have hds : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) d s :=
      (contMDiffOn_chart.contMDiffAt (d.open_source.mem_nhds hs)).mdifferentiableAt (n := ∞) (by simp)
    rw [mfderiv, ite_eq_left_iff.mpr (fun h => (h hds).elim)]
    change _ = fderivWithin ℝ P (range (id : E → E)) (c s) U
    rw [Set.range_id, fderivWithin_univ]
  rw [eq.extDeriv_eq, extDeriv_pullback hd hp (by simp), hz,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> exact (ht' _).symm

private def chartX (p s : M) (m : Fin dimC) : E :=
  forward (B := E) p s (frameΩ s m)

private def chartY (p s : M) (m : Fin dimC) : E :=
  forward (B := E) p s (J • frameΩ s m)

/-- The contraction ΛdΩ in the centred coordinates of a tangent space. -/
def leeForm (s : M) : E →L[ℝ] ℝ :=
  contraction (extDeriv (plot Ω (chartAt E s).symm) (chartAt E s s))
    (fun m => frameΩ s m) (fun m => J • frameΩ s m)

private def localLee (p s : M) : E →L[ℝ] ℝ :=
  contraction (extDeriv (plot Ω (chartAt E p).symm) (chartAt E p s))
    (chartX Ω hΩ p s) (chartY Ω hΩ p s)

private theorem localLee_overlap (p s : M) (hs : s ∈ (chartAt E p).source) (Z : E) :
    localLee Ω hΩ p s (forward (B := E) p s Z) = leeForm Ω hΩ s Z := by
  unfold localLee leeForm
  rw [contraction_apply, contraction_apply]
  exact Finset.sum_congr rfl fun m _ => overlap Ω hΩ p s hs _ _ _

private def localDensity (p : M) (y : E) : ℝ :=
  ((dimC).factorial : ℝ) * KahlerMatrix.root (cmat p) y

private def localInverse (p : M) :=
  KahlerMatrix.weighted (cmat p) (dimC).factorial

private theorem form_at (p : M) (y : E) (hy : y ∈ (chartAt E p).target) :
    InverseFormAt realBasis (localDensity Ω hΩ p) (localInverse Ω hΩ p)
      (fun i j z => -cmat p z i j) y := by
  apply InverseFormAt.of_matrix (A := cmat p) realBasis
    (c := ((dimC).factorial : ℝ)) (by positivity) (matrix_regular Ω hΩ p y hy)
    (invertible (metricΩ) realBasis (fr := frameΩ) (unitaryFrame_spec Ω hΩ) p y hy)
  · have h := inverse_skew (metricΩ) realBasis (fr := frameΩ) (unitaryFrame_spec Ω hΩ) p _
      ((chartAt E p).map_target hy)
    rwa [(chartAt E p).right_inv hy] at h
  · intro i j
    have h := (form_germ Ω hΩ p y hy i j).self_of_nhds
    have h' := (form_germ Ω hΩ p y hy j i).self_of_nhds
    exact neg_injective (h.trans ((swap_two _ _ _).trans (congrArg Neg.neg h'.symm)))

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M]

local notation "coverΩ" => MetricTensor.cover (baseMetric Ω hΩ) (Module.finBasis ℝ E) (Module.finrank ℂ E)

private theorem density_at (p s : M) (hs : s ∈ (chartAt E p).source) :
    ((coverΩ).patch p).jac s * localDensity Ω hΩ p (chartAt E p s) = 1 := by
  have hj : ((coverΩ).patch p).jac s = ((metricΩ).density realBasis dimC p s)⁻¹ :=
    indicator_of_mem hs _
  unfold localDensity
  rw [hj, root_density (metricΩ) realBasis p s hs,
    inv_mul_cancel₀ ((metricΩ).density_pos realBasis dimC p s hs).ne']

private theorem inverse_at (p s : M) (hs : s ∈ (chartAt E p).source)
    (R : E →L[ℝ] E →L[ℝ] ℝ) :
    ((coverΩ).patch p).jac s *
      (∑ j, ∑ l, localInverse Ω hΩ p j l (chartAt E p s) * R (realBasis j) (realBasis l)) =
    ∑ k, (R (chartX Ω hΩ p s k) (chartY Ω hΩ p s k) -
      R (chartY Ω hΩ p s k) (chartX Ω hΩ p s k)) :=
  (weighted_inverse (metricΩ) realBasis (n := dimC) p s hs R).trans
    (contraction_bivector (metricΩ) realBasis (fr := frameΩ) (unitaryFrame_spec Ω hΩ) p s hs R)

private theorem localLee_eq (p s : M) (hs : s ∈ (chartAt E p).source)
    (k : Fin (Module.finrank ℝ E)) :
    localLee Ω hΩ p s (realBasis k) = leeCoeff realBasis (localDensity Ω hΩ p)
      (localInverse Ω hΩ p) (fun i j z => -cmat p z i j) (chartAt E p s) k := by
  have hy := (chartAt E p).map_source hs
  exact chart_lee ((plot_smooth Ω hΩ p _ hy).differentiableAt (by simp)) realBasis
    (chartX Ω hΩ p s) (chartY Ω hΩ p s) (form_germ Ω hΩ p _ hy) (form_at Ω hΩ p _ hy).pos
    (density_at Ω hΩ p s hs) (inverse_at Ω hΩ p s hs) k

variable [CompactSpace M] [T2Space M]

local notation "metricAtlas" => MetricTensor.atlas (baseMetric Ω hΩ) (Module.finBasis ℝ E) (Module.finrank ℂ E)

/-- The atlas data and the Lee coefficients of a Hermitian form.
The reference measure is identified with Ω^n by wedgeVolume_eq_metric. -/
def hermitianVolume : HermitianVolume metricAtlas dimC where
  D i := localInverse Ω hΩ ((coverΩ).index i)
  W i j l y := -cmat ((coverΩ).index i) y j l
  r i := localDensity Ω hΩ ((coverΩ).index i)
  v i := chartX Ω hΩ ((coverΩ).index i)
  w i := chartY Ω hΩ ((coverΩ).index i)
  Lx s j := leeForm Ω hΩ s (frameΩ s j)
  Ly s j := leeForm Ω hΩ s (J • frameΩ s j)
  coeff i := localLee Ω hΩ ((coverΩ).index i)
  density i s hs := density_at Ω hΩ ((coverΩ).index i) s hs
  localData i y hy := form_at Ω hΩ ((coverΩ).index i) y hy
  leeBasis i s hs := localLee_eq Ω hΩ ((coverΩ).index i) s hs
  leeX i s hs j := localLee_overlap Ω hΩ ((coverΩ).index i) s hs (frameΩ s j)
  leeY i s hs j := localLee_overlap Ω hΩ ((coverΩ).index i) s hs (J • frameΩ s j)
  inverse i s hs := inverse_at Ω hΩ ((coverΩ).index i) s hs

theorem hermitianVolume_adapted :
    AdaptedAtlas metricAtlas frameΩ (hermitianVolume Ω hΩ).v (hermitianVolume Ω hΩ).w := by
  apply AdaptedAtlas.of_preferred (fun i => ⟨(coverΩ).index i, rfl⟩)
  · intro i s hs j
    exact LinearMap.congr_fun (forward_deriv ((coverΩ).index i) s hs).symm (frameΩ s j)
  · intro i s hs j
    exact LinearMap.congr_fun (forward_deriv ((coverΩ).index i) s hs).symm (J • frameΩ s j)

theorem hermitianVolume_smooth (i : Fin (metricAtlas).count) (j l : Fin (metricAtlas).dim)
    (y : E) (hy : y ∈ ((metricAtlas).patch i).chart.target) :
    ContDiffAt ℝ 1 ((hermitianVolume Ω hΩ).D i j l) y :=
  KahlerMatrix.smooth_weighted (A := cmat ((coverΩ).index i))
    (matrix_regular Ω hΩ ((coverΩ).index i) y hy)
    (invertible (metricΩ) realBasis (fr := frameΩ) (unitaryFrame_spec Ω hΩ)
      ((coverΩ).index i) y hy) _ _ _

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {v : M → Fin (Module.finrank ℂ E) → V}
    {s : ∀ p, Frame (unitaryFrame Ω hΩ) v p (E × V)} (u : ∀ p, GraphGauge (s p))

include u in
/-- Proposition 3.14 with the Lee terms and volume determined by Ω.
No closedness or trace condition is imposed on the form. -/
theorem integrated_hermitian (a : TensorCharts s metricAtlas) :
    (∫ p, (u p).gauge.defectNorm ∂wedgeVolume Ω hΩ) =
      (∫ p, (s p).primeNorm ∂wedgeVolume Ω hΩ) +
      (1/2 : ℝ) * (∫ p, (s p).total ∂wedgeVolume Ω hΩ) +
      ∫ p, (torsionPair s (hermitianVolume Ω hΩ) (-1) p -
        torsionPair s (hermitianVolume Ω hΩ) 1 p) ∂wedgeVolume Ω hΩ := by
  rw [wedgeVolume_eq_metric hΩ]
  exact TensorCharts.integrated_tensor (hermitianVolume_adapted Ω hΩ)
    (hermitianVolume_smooth Ω hΩ) u a

end Frame
end NonlinearBKNMorphism.ChernLu
