import ComplexFiberBundle.Geometry.Hitchin.TraceCoordinates.HitchinTraceSliceChart

/-! # Reconstruction of matrix multiplication from word traces -/

noncomputable section

open Filter Set
open Module (Basis)
open scoped ContDiff Topology

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {ι J K : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype K] [DecidableEq K]

local notation "Mat" => Matrix ι ι ℂ

private def traceLeft (a : Mat) : Mat →ₗ[ℂ] ℂ where
  toFun b := (a * b).trace
  map_add' b c := by rw [mul_add,Matrix.trace_add]
  map_smul' c b := by
    change (a * (c • b)).trace = c • (a * b).trace
    rw [mul_smul_comm,Matrix.trace_smul]

/-- The trace form on the full matrix algebra is nondegenerate. -/
theorem matrix_eq_zero_of_trace_mul (a : Mat)
    (h : ∀ b : Mat, (a * b).trace = 0) : a = 0 := by
  ext i j
  have entry := h (Matrix.single j i 1)
  simpa [Matrix.trace_mul_single] using entry

/-- Gram matrix of the complex trace form on a finite matrix family. -/
def wordTraceGram (values : K → Mat) : Matrix K K ℂ :=
  Matrix.of fun i j => (values i * values j).trace

omit [DecidableEq ι] [DecidableEq K] in
theorem wordTraceGram_mulVec (values : K → Mat) (c : K → ℂ) :
    (wordTraceGram values).mulVec c = fun i => (values i * ∑ j, c j • values j).trace := by
  classical
  funext i
  change (∑ j, (values i * values j).trace * c j) = traceLeft (values i) (∑ j, c j • values j)
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_smul]
    exact mul_comm _ _

/-- The trace Gram matrix of a basis is invertible. -/
theorem wordTraceGram_det_ne_zero (b : Basis K ℂ Mat) :
    (wordTraceGram b).det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  change Function.Injective (Matrix.mulVecLin (wordTraceGram b))
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro c hc
  change (wordTraceGram b).mulVec c = 0 at hc
  let a := ∑ j, c j • b j
  have onBasis (i : K) : traceLeft a (b i) = 0 := by
    change (a * b i).trace = 0
    rw [Matrix.trace_mul_comm]
    exact congrFun ((wordTraceGram_mulVec b c).symm.trans hc) i
  have eq : traceLeft a = 0 := by
    apply b.ext
    exact onBasis
  have zero : a = 0 := matrix_eq_zero_of_trace_mul a (fun m => DFunLike.congr_fun eq m)
  apply (Submodule.mem_bot ℂ).2
  exact funext (Fintype.linearIndependent_iff.mp b.linearIndependent c zero)

omit [DecidableEq ι] in
theorem linearIndependent_of_wordTraceGram_det_ne_zero (values : K → Mat)
    (h : (wordTraceGram values).det ≠ 0) : LinearIndependent ℂ values := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have eq : (wordTraceGram values).mulVec c = (wordTraceGram values).mulVec 0 := by
    rw [wordTraceGram_mulVec, hc,Matrix.mulVec_zero]
    funext i
    simp
  have hu := (Matrix.isUnit_iff_isUnit_det (wordTraceGram values)).mpr (isUnit_iff_ne_zero.mpr h)
  exact fun j => congrFun (Matrix.mulVec_injective_iff_isUnit.mpr hu eq) j

section FullBasis

/-- A matrix family with a nondegenerate Gram matrix and the correct
cardinality is a basis. -/
def basisOfWordTraceGram [Nonempty K] (reference : Basis K ℂ Mat) (values : K → Mat)
    (h : (wordTraceGram values).det ≠ 0) : Basis K ℂ Mat :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_of_wordTraceGram_det_ne_zero values h)
    (Module.finrank_eq_card_basis reference).symm

omit [DecidableEq ι] in
@[simp] theorem basisOfWordTraceGram_apply [Nonempty K] (reference : Basis K ℂ Mat) (values : K → Mat)
    (h : (wordTraceGram values).det ≠ 0) (j : K) :
    basisOfWordTraceGram reference values h j = values j := by
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) j

/-- Recover a matrix in the reference frame by inverting the trace
Gram matrix against the traces of its pairings. -/
def reconstructMatrixFromTraces (reference : Basis K ℂ Mat)
    (gram : Matrix K K ℂ) (pairings : K → ℂ) : Mat :=
  reference.equivFun.symm (gram⁻¹.mulVec pairings)

theorem reconstructMatrixFromTraces_basis (reference b : Basis K ℂ Mat) (a : Mat) :
    reconstructMatrixFromTraces reference (wordTraceGram b) (fun i => (b i * a).trace) =
      reference.equivFun.symm (b.equivFun a) := by
  have eq : (wordTraceGram b).mulVec (b.equivFun a) = fun i => (b i * a).trace := by
    rw [wordTraceGram_mulVec,b.sum_equivFun]
  unfold reconstructMatrixFromTraces
  rw [← eq,Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (wordTraceGram_det_ne_zero b)),Matrix.one_mulVec]

omit [Fintype ι] [DecidableEq ι] in
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem continuousAt_reconstructMatrixFromTraces (reference : Basis K ℂ Mat)
    (gram : Matrix K K ℂ) (pairings : K → ℂ)
    (nonzero : gram.det ≠ 0) :
    ContinuousAt (fun q : Matrix K K ℂ × (K → ℂ) => reconstructMatrixFromTraces reference q.1 q.2)
      (gram,pairings) := by
  have inv : ContinuousAt (Inv.inv : Matrix K K ℂ → Matrix K K ℂ) gram := by
    refine continuousAt_matrix_inv gram ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ nonzero
  have invFirst : ContinuousAt (fun q : Matrix K K ℂ × (K → ℂ) => q.1⁻¹) (gram,pairings) :=
    inv.comp continuous_fst.continuousAt
  have mul : Continuous (fun q : Matrix K K ℂ × (K → ℂ) => q.1.mulVec q.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  have linear : Continuous (reference.equivFun.symm : (K → ℂ) → Mat) :=
    reference.equivFun.symm.toLinearMap.continuous_of_finiteDimensional
  have pair : ContinuousAt (fun q : Matrix K K ℂ × (K → ℂ) => (q.1⁻¹,q.2)) (gram,pairings) :=
    invFirst.prodMk continuousAt_snd
  have mulAt : ContinuousAt (fun q : Matrix K K ℂ × (K → ℂ) => q.1⁻¹.mulVec q.2) (gram,pairings) :=
    ContinuousAt.comp_of_eq (g := fun r : Matrix K K ℂ × (K → ℂ) => r.1.mulVec r.2)
      (f := fun q : Matrix K K ℂ × (K → ℂ) => (q.1⁻¹,q.2)) mul.continuousAt pair rfl
  exact ContinuousAt.comp (g := reference.equivFun.symm) linear.continuousAt mulAt

set_option maxHeartbeats 1800000 in
/-- The reconstructed matrix varies holomorphically wherever the
trace Gram matrix is invertible. -/
theorem analyticAt_reconstructMatrixFromTraces (reference : Basis K ℂ Mat)
    (gram : Matrix K K ℂ) (pairings : K → ℂ) (nonzero : gram.det ≠ 0) :
    AnalyticAt ℂ (fun q : Matrix K K ℂ × (K → ℂ) =>
      reconstructMatrixFromTraces reference q.1 q.2) (gram,pairings) := by
  let M := Matrix K K ℂ
  let V := K → ℂ
  have isUnitGram : IsUnit gram :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr nonzero)
  obtain ⟨unit,hu⟩ := isUnitGram
  have inverse : AnalyticAt ℂ (Inv.inv : M → M) gram := by
    rw [show (Inv.inv : M → M) = Ring.inverse from funext Matrix.nonsing_inv_eq_ringInverse, ← hu]
    exact analyticAt_inverse (𝕜 := ℂ) unit
  let entries : M ≃L[ℂ] (K → K → ℂ) :=
    (Matrix.ofLinearEquiv ℂ).toContinuousLinearEquiv.symm
  let entry (i j : K) : M →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : K => ℂ) j).comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : K => K → ℂ) i).comp entries.toContinuousLinearMap)
  have invFirst : ContDiffAt ℂ ω (fun q : M × V => q.1⁻¹) (gram,pairings) :=
    inverse.contDiffAt.comp _ contDiffAt_fst
  have smooth : ContDiffAt ℂ ω (fun q : M × V => q.1⁻¹.mulVec q.2) (gram,pairings) := by
    apply contDiffAt_pi.mpr
    intro i
    unfold Matrix.mulVec dotProduct
    apply ContDiffAt.sum
    intro j _
    let coordinate := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : K => ℂ) j
    exact ((entry i j).contDiff.contDiffAt.comp _ invFirst).mul
      (coordinate.contDiff.contDiffAt.comp _ contDiffAt_snd)
  exact (reference.equivFun.symm.toLinearMap.toContinuousLinearMap.contDiff.contDiffAt.comp
    (gram,pairings) smooth).analyticAt

end FullBasis

section FiniteData

variable [Nonempty K]

/-- Pairwise and triple traces recover the multiplication table on a
fixed reference matrix space. -/
def reconstructMultiplication (b : Basis K ℂ Mat) (gram : Matrix K K ℂ)
    (triple : K → K → K → ℂ) (a c : Mat) : Mat :=
  ∑ i, ∑ j, (b.equivFun a i * b.equivFun c j) • reconstructMatrixFromTraces b gram (triple i j)

/-- Evaluation from the reference space to a matrix family with
nondegenerate trace Gram matrix. -/
def wordFrameEvaluation (b : Basis K ℂ Mat) (values : K → Mat)
    (nonzero : (wordTraceGram values).det ≠ 0) : Mat ≃ₗ[ℂ] Mat :=
  b.equivFun.trans (basisOfWordTraceGram b values nonzero).equivFun.symm

theorem wordFrameEvaluation_reconstruct (b : Basis K ℂ Mat) (values : K → Mat)
    (nonzero : (wordTraceGram values).det ≠ 0) (a : Mat) :
    wordFrameEvaluation b values nonzero
      (reconstructMatrixFromTraces b (wordTraceGram values) (fun i => (values i * a).trace)) = a := by
  let b' := basisOfWordTraceGram b values nonzero
  have eq : (b' : K → Mat) = values := funext (basisOfWordTraceGram_apply b values nonzero)
  have h := reconstructMatrixFromTraces_basis b b' a
  have recon : reconstructMatrixFromTraces b (wordTraceGram values) (fun i => (values i * a).trace) =
      b.equivFun.symm (b'.equivFun a) := by
    simpa only [eq] using h
  rw [recon]
  change b'.equivFun.symm (b.equivFun (b.equivFun.symm (b'.equivFun a))) = a
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.symm_apply_apply]

theorem wordFrameEvaluation_reconstructMultiplication (b : Basis K ℂ Mat) (values : K → Mat)
    (nonzero : (wordTraceGram values).det ≠ 0) (a c : Mat) :
    wordFrameEvaluation b values nonzero
      (reconstructMultiplication b (wordTraceGram values)
        (fun i j k => (values k * (values i * values j)).trace) a c) =
      wordFrameEvaluation b values nonzero a * wordFrameEvaluation b values nonzero c := by
  let b' := basisOfWordTraceGram b values nonzero
  have image (x : Mat) : wordFrameEvaluation b values nonzero x = ∑ i, b.equivFun x i • values i := by
    change b'.equivFun.symm (b.equivFun x) = _
    simp only [Basis.equivFun_symm_apply,b',basisOfWordTraceGram_apply]
  rw [image a,image c]
  simp only [reconstructMultiplication,map_sum,map_smul,wordFrameEvaluation_reconstruct]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_mul_assoc,mul_smul_comm,smul_smul]

omit [Nonempty K] [DecidableEq ι] in
theorem continuousAt_reconstructMultiplication (b : Basis K ℂ Mat)
    (gram : Matrix K K ℂ) (triple : K → K → K → ℂ) (a c : Mat)
    (nonzero : gram.det ≠ 0) :
    ContinuousAt (fun q : (Matrix K K ℂ × (K → K → K → ℂ)) × (Mat × Mat) =>
      reconstructMultiplication b q.1.1 q.1.2 q.2.1 q.2.2) ((gram,triple),(a,c)) := by
  let x := ((gram,triple),(a,c))
  let T := (Matrix K K ℂ × (K → K → K → ℂ)) × (Mat × Mat)
  have coordinate (i : K) : Continuous (fun a : Mat => b.equivFun a i) :=
    (continuous_apply i).comp b.equivFun.toContinuousLinearEquiv.continuous
  have gramCont : Continuous (fun q : T => q.1.1) := continuous_fst.comp continuous_fst
  have tripleCont (i j : K) : Continuous (fun q : T => q.1.2 i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp (continuous_snd.comp continuous_fst))
  have term (i j : K) : ContinuousAt
      (fun q : T => reconstructMatrixFromTraces b q.1.1 (q.1.2 i j)) x := by
    let pull : T → Matrix K K ℂ × (K → ℂ) := fun q => (q.1.1,q.1.2 i j)
    have hPull : ContinuousAt pull x :=
      gramCont.continuousAt.prodMk (tripleCont i j).continuousAt
    exact ContinuousAt.comp_of_eq (f := pull)
      (g := fun q : Matrix K K ℂ × (K → ℂ) => reconstructMatrixFromTraces b q.1 q.2)
      (continuousAt_reconstructMatrixFromTraces b gram (triple i j) nonzero) hPull rfl
  have first (i : K) : Continuous (fun q : T => b.equivFun q.2.1 i) :=
    (coordinate i).comp (continuous_fst.comp continuous_snd)
  have second (j : K) : Continuous (fun q : T => b.equivFun q.2.2 j) :=
    (coordinate j).comp (continuous_snd.comp continuous_snd)
  change ContinuousAt _ x
  unfold reconstructMultiplication ContinuousAt
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (((first i).mul (second j)).continuousAt.smul (term i j)).tendsto

end FiniteData

section MultiplicationTable

set_option backward.isDefEq.respectTransparency false

private def tableTerm (b : Basis K ℂ Mat) (i j : K) :
    Mat →L[ℂ] (Mat →L[ℂ] (Mat →L[ℂ] Mat)) :=
  let p (j : K) := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : K => ℂ) j).comp
    b.equivFun.toContinuousLinearEquiv.toContinuousLinearMap)
  (ContinuousLinearMap.smulRightL ℂ Mat (Mat →L[ℂ] Mat) (p i)).comp
    (ContinuousLinearMap.smulRightL ℂ Mat Mat (p j))

/-- Reconstruction in the normed space of continuous bilinear
multiplications, using the finite trace table. -/
def reconstructBilinearMultiplication (b : Basis K ℂ Mat) (gram : Matrix K K ℂ)
    (triple : K → K → K → ℂ) : Mat →L[ℂ] (Mat →L[ℂ] Mat) :=
  ∑ i, ∑ j, tableTerm b i j (reconstructMatrixFromTraces b gram (triple i j))

theorem reconstructBilinearMultiplication_apply (b : Basis K ℂ Mat) (gram : Matrix K K ℂ)
    (triple : K → K → K → ℂ) (a c : Mat) :
    reconstructBilinearMultiplication b gram triple a c = reconstructMultiplication b gram triple a c := by
  simp only [reconstructBilinearMultiplication,reconstructMultiplication,ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change b.equivFun a i • (b.equivFun c j • reconstructMatrixFromTraces b gram (triple i j)) = _
  rw [smul_smul]

set_option maxHeartbeats 1100000 in
set_option synthInstance.maxHeartbeats 250000 in
set_option maxSynthPendingDepth 6 in
theorem continuousAt_reconstructBilinearMultiplication (b : Basis K ℂ Mat)
    (gram : Matrix K K ℂ) (triple : K → K → K → ℂ) (nonzero : gram.det ≠ 0) :
    ContinuousAt (fun q : Matrix K K ℂ × (K → K → K → ℂ) =>
      reconstructBilinearMultiplication b q.1 q.2) (gram,triple) := by
  let X := Matrix K K ℂ × (K → K → K → ℂ)
  let point : X := (gram,triple)
  have hTerm (i j : K) : ContinuousAt
      (fun q : X => reconstructMatrixFromTraces b q.1 (q.2 i j)) point := by
    let f (q : X) : Matrix K K ℂ × (K → ℂ) := (q.1,q.2 i j)
    have con : ContinuousAt f point := continuousAt_fst.prodMk
      (((continuous_apply j).comp ((continuous_apply i).comp continuous_snd)).continuousAt)
    exact ContinuousAt.comp_of_eq (f := f)
      (g := fun q => reconstructMatrixFromTraces b q.1 q.2)
      (continuousAt_reconstructMatrixFromTraces b gram (triple i j) nonzero) con rfl
  change ContinuousAt (fun q : X => reconstructBilinearMultiplication b q.1 q.2) point
  unfold reconstructBilinearMultiplication ContinuousAt
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    ((tableTerm b i j).continuous.continuousAt.comp (hTerm i j)).tendsto

set_option maxHeartbeats 1800000 in
set_option maxSynthPendingDepth 6 in
set_option synthInstance.maxHeartbeats 250000 in
/-- Pair and triple trace data determine the product holomorphically
on the open set where the trace Gram matrix is invertible. -/
theorem analyticAt_reconstructBilinearMultiplication (b : Basis K ℂ Mat)
    (gram : Matrix K K ℂ) (triple : K → K → K → ℂ) (nonzero : gram.det ≠ 0) :
    AnalyticAt ℂ (fun q : Matrix K K ℂ × (K → K → K → ℂ) =>
      reconstructBilinearMultiplication b q.1 q.2) (gram,triple) := by
  let Data := Matrix K K ℂ × (K → K → K → ℂ)
  let point : Data := (gram,triple)
  have hTerm (i j : K) : ContDiffAt ℂ ω
      (fun q : Data => reconstructMatrixFromTraces b q.1 (q.2 i j)) point := by
    let first := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : K => K → K → ℂ) i
    let second := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : K => K → ℂ) j
    let input (q : Data) : Matrix K K ℂ × (K → ℂ) := (q.1,q.2 i j)
    have h : ContDiffAt ℂ ω input point :=
      contDiffAt_fst.prodMk ((second.contDiff.comp first.contDiff).contDiffAt.comp _ contDiffAt_snd)
    let recover (q : Matrix K K ℂ × (K → ℂ)) : Mat :=
      reconstructMatrixFromTraces b q.1 q.2
    have recAt : AnalyticAt ℂ recover (input point) :=
      analyticAt_reconstructMatrixFromTraces b gram (triple i j) nonzero
    exact ContDiffAt.comp (f := input) (g := recover) point recAt.contDiffAt h
  apply ContDiffAt.analyticAt
  unfold reconstructBilinearMultiplication
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  exact (tableTerm b i j).contDiff.contDiffAt.comp _ (hTerm i j)

end MultiplicationTable

section WordBasis

variable [Nonempty ι]

/-- Irreducibility supplies an ordered basis consisting of actual word
values, by Burnside's theorem and finite-dimensional basis extraction. -/
theorem exists_matrixWordBasis (u : J → Mat)
    (irreducible : ∀ S : Submodule ℂ (ι → ℂ),
      (∀ j v, v ∈ S → (u j).mulVec v ∈ S) → S = ⊥ ∨ S = ⊤) :
    ∃ b : Basis (Fin (Module.finrank ℂ Mat)) ℂ Mat,
      ∃ w : Fin (Module.finrank ℂ Mat) → FreeMonoid J, ∀ j, b j = matrixWordValue u (w j) := by
  classical
  let R := range (matrixWordValue u)
  have spans : Submodule.span ℂ R = ⊤ := matrixWordValue_span_eq_top_of_irreducible u irreducible
  obtain ⟨f,hf,hspan,indep⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ R
  have card : Module.finrank ℂ (Submodule.span ℂ R) = Module.finrank ℂ Mat := by
    rw [spans,finrank_top]
  let e := finCongr card.symm
  let b : Basis (Fin (Module.finrank ℂ Mat)) ℂ Mat :=
    (Basis.mk indep (by rw [hspan,spans])).reindex e.symm
  choose w hw using hf
  refine ⟨b,fun j => w (e j),fun j => ?_⟩
  simpa [b] using (hw (e j)).symm

end WordBasis

section WordTraceData

variable [Nonempty K]

/-- The polynomial trace data for a word frame. The components are
traces of products of two frame words, of three frame words, and of
a frame word with a generator. -/
def wordTraceData (word : K → FreeMonoid J) (values : J → Mat) :
    (Matrix K K ℂ × (K → K → K → ℂ)) × (J → K → ℂ) :=
  ((wordTraceGram (matrixWordValue values ∘ word),
    fun i j k => (matrixWordValue values (word k * (word i * word j))).trace),
    fun j k => (matrixWordValue values (word k * FreeMonoid.of j)).trace)

omit [Nonempty K] [Fintype K] [DecidableEq K] in
/-- Convergence of the finite trace functions in the table implies
convergence of the corresponding finite trace data. -/
theorem tendsto_wordTraceData {X : Type*} {l : Filter X}
    (word : K → FreeMonoid J) (points : X → J → Mat) (base : J → Mat)
    (traces : ∀ w : FreeMonoid J,
      Tendsto (fun s => (matrixWordValue (points s) w).trace) l (𝓝 (matrixWordValue base w).trace)) :
    Tendsto (fun s => wordTraceData word (points s)) l (𝓝 (wordTraceData word base)) := by
  apply Tendsto.prodMk_nhds
  · apply Tendsto.prodMk_nhds
    · apply tendsto_pi_nhds.2
      intro i
      apply tendsto_pi_nhds.2
      intro j
      simpa only [wordTraceData,wordTraceGram,Matrix.of_apply,Function.comp_apply,map_mul] using
        traces (word i * word j)
    · exact tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun k =>
        traces (word k * (word i * word j))
  · exact tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun k => traces (word k * FreeMonoid.of j)

/-- With an invertible trace Gram matrix, the recovered multiplication
and generators evaluate to ordinary multiplication and the actual
generator values. -/
theorem wordTraceData_reconstructs (b : Basis K ℂ Mat) (word : K → FreeMonoid J) (u : J → Mat)
    (nonzero : (wordTraceData word u).1.1.det ≠ 0) :
    let data := wordTraceData word u
    let values := matrixWordValue u ∘ word
    let e := wordFrameEvaluation b values nonzero
    (∀ a c, e (reconstructBilinearMultiplication b data.1.1 data.1.2 a c) = e a * e c) ∧
      (∀ j, e (reconstructMatrixFromTraces b data.1.1 (data.2 j)) = u j) := by
  constructor
  · intro a c
    rw [reconstructBilinearMultiplication_apply]
    simpa only [wordTraceData,map_mul,Function.comp_apply] using
      wordFrameEvaluation_reconstructMultiplication b (matrixWordValue u ∘ word) nonzero a c
  · intro j
    simpa only [wordTraceData,map_mul,matrixWordValue_of,Function.comp_apply] using
      wordFrameEvaluation_reconstruct b (matrixWordValue u ∘ word) nonzero (u j)

/-- At the reference tuple the reconstructed multiplication and
generators agree with the original matrix operations. -/
theorem wordTraceData_reconstructs_reference (b : Basis K ℂ Mat)
    (word : K → FreeMonoid J) (u : J → Mat) (basis_eq : ∀ i, b i = matrixWordValue u (word i)) :
    let data := wordTraceData word u
    (reconstructBilinearMultiplication b data.1.1 data.1.2 = ContinuousLinearMap.mul ℂ Mat) ∧
      (∀ j, reconstructMatrixFromTraces b data.1.1 (data.2 j) = u j) := by
  have eq : matrixWordValue u ∘ word = (b : K → Mat) := funext fun i => (basis_eq i).symm
  have nz : (wordTraceData word u).1.1.det ≠ 0 := by
    change (wordTraceGram (matrixWordValue u ∘ word)).det ≠ 0
    rw [eq]
    exact wordTraceGram_det_ne_zero b
  let e := wordFrameEvaluation b (matrixWordValue u ∘ word) nz
  have eb : basisOfWordTraceGram b (matrixWordValue u ∘ word) nz = b := by
    ext i j k
    exact congrArg (fun a : Mat => a j k)
      ((basisOfWordTraceGram_apply b (matrixWordValue u ∘ word) nz i).trans (basis_eq i).symm)
  have eId (a : Mat) : e a = a := by
    change (basisOfWordTraceGram b (matrixWordValue u ∘ word) nz).equivFun.symm (b.equivFun a) = a
    rw [eb,LinearEquiv.symm_apply_apply]
  obtain ⟨hm,hg⟩ := wordTraceData_reconstructs b word u nz
  refine ⟨?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro c
    have h := hm a c
    change e _ = e a * e c at h
    simpa only [eId] using! h
  · intro j
    have h := hg j
    change e _ = _ at h
    rwa [eId] at h

end WordTraceData

end NonlinearHodge.PaperGeometry.RelativeHolonomy
