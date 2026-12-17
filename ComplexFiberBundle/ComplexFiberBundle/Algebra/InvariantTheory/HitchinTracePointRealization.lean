import ComplexFiberBundle.Algebra.InvariantTheory.HitchinTracePointRelations
import Mathlib.Algebra.Ring.GeomSum

/-! # Local realization of points of the surface trace algebra -/

noncomputable section

open Filter Set
open scoped BigOperators ContDiff Topology

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype K] [DecidableEq K] [Nonempty K] {g : ℕ}

local notation "Mat" => Matrix ι ι ℂ
local notation "Gen" => Fin g × Bool
local notation "H" => determinantOneMatrixUnits ι
local notation "Rep" => RepresentedSurface g H
local notation "Values" => LocalizedTraceVariable K Gen → ℂ
local notation "Bilin" => Mat →L[ℂ] (Mat →L[ℂ] Mat)

omit [DecidableEq ι] [Nonempty ι] [Nonempty K] in
private theorem traceValues_det_ne_zero {frame : K → FreeMonoid Gen} {v : Values}
    (h : SurfaceTraceTableIdentities frame (Fintype.card ι) v) :
    (traceValuesGram v).det ≠ 0 := by
  intro hz
  have e := h.inverse_det
  rw [hz,zero_mul] at e
  exact zero_ne_one e

omit [DecidableEq ι] [Nonempty ι] [Nonempty K] in
private theorem traceValues_inverse_eq {frame : K → FreeMonoid Gen} {v : Values}
    (h : SurfaceTraceTableIdentities frame (Fintype.card ι) v) :
    v none = (traceValuesGram v).det⁻¹ := by
  have nz := traceValues_det_ne_zero h
  apply mul_left_cancel₀ nz
  rw [h.inverse_det,mul_inv_cancel₀ nz]

omit [Nonempty K] in
set_option maxHeartbeats 2200000 in
/-- An isomorphism of the reconstructed product with the full matrix
product realizes the trace values once its generators have determinant one. -/
theorem exists_rep_of_normalizedTraceValues {v : Values} (frame : K → FreeMonoid Gen)
    (h : SurfaceTraceTableIdentities frame (Fintype.card ι) v)
    (e : (K → ℂ) ≃ₗ[ℂ] Mat)
    (mult : ∀ a b, e (traceValuesProduct v a b) = e a * e b)
    (det : ∀ j, (e (traceValuesGenerator v j)).det = 1) :
    ∃ u : Rep, representedSurface_matrices u = (fun j => e (traceValuesGenerator v j)) ∧
      localizedTraceVariableValue (wordTraceData frame (representedSurface_matrices u)) = v := by
  let tuple (j : Gen) := e (traceValuesGenerator v j)
  let L := matrixLeftRegularHom e
  have regular (j : Gen) : traceValuesRegular v j = L (tuple j) :=
    (matrixLeftRegularHom_eq_traceTableLeftMatrix e _ _ _ mult _).symm
  have word (w : FreeMonoid Gen) : traceValuesRegularWord v w = L (matrixWordValue tuple w) := by
    induction w using FreeMonoid.inductionOn with
    | one => simp only [map_one]
    | of j => simpa only [traceValuesRegularWord,FreeMonoid.lift_eval_of,matrixWordValue_of] using regular j
    | mul a b ha hb => simp only [map_mul,ha,hb]
  have unit (j : Gen) : IsUnit (tuple j) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (by change IsUnit (e (traceValuesGenerator v j)).det; rw [det]; exact isUnit_one)
  have equation : matrixSurfaceRelator tuple (List.finRange g) = 1 := by
    have rel := matrixLeftRegularHom_relator e tuple unit
      (fun j => (congrArg Matrix.det (regular j)).symm.trans (h.regular_det j)) (List.finRange g)
    have r := h.relator
    rw [show traceValuesRegular v = fun j => L (tuple j) from funext regular] at r
    exact matrixLeftRegularHom_injective e (rel.trans (r.trans (map_one L).symm))
  obtain ⟨u,hu⟩ := (exists_representedSurface_iff_matrixEquations tuple).mpr ⟨det,equation⟩
  have matrixValues : representedSurface_matrices u = tuple := funext hu
  have traceMatch (i : LocalizedTraceVariable K Gen) (w : FreeMonoid Gen)
      (hi : localizedTraceVariableWord frame i = some w) :
      (matrixWordValue tuple w).trace = v i := by
    have eq := h.regular_trace i w hi
    rw [word,trace_matrixLeftRegularHom] at eq
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) eq
  have remaining (i : LocalizedTraceVariable K Gen) (w : FreeMonoid Gen)
      (hi : localizedTraceVariableWord frame i = some w) :
      localizedTraceVariableValue (wordTraceData frame tuple) i = v i := by
    rw [localizedTraceVariableValue_eq_wordTrace,hi]
    exact traceMatch i w hi
  have gram : (wordTraceData frame tuple).1.1 = traceValuesGram v := by
    ext i j
    exact remaining (some (.inl (i,j))) (frame i * frame j) rfl
  refine ⟨u,matrixValues,?_⟩
  rw [matrixValues]
  funext i
  cases i with
  | none =>
    change (wordTraceData frame tuple).1.1.det⁻¹ = v none
    rw [gram,traceValues_inverse_eq h]
  | some i =>
    rcases i with ⟨k,l⟩ | ⟨k,l,m⟩ | ⟨j,k⟩
    · exact remaining _ _ rfl
    · exact remaining _ _ rfl
    · exact remaining _ _ rfl

private theorem eventually_pow_eq_one_iff (n : ℕ) (hn : n ≠ 0) :
    ∀ᶠ z : ℂ in 𝓝 1, z ^ n = 1 → z = 1 := by
  have c : Continuous (fun z : ℂ => ∑ i ∈ Finset.range n, z ^ i) :=
    continuous_finsetSum _ fun i _ => continuous_pow i
  have nz : (∑ i ∈ Finset.range n, (1 : ℂ) ^ i) ≠ 0 := by simp [hn]
  filter_upwards [c.continuousAt.eventually (isOpen_ne.mem_nhds nz)] with z hz hp
  have eq := geom_sum_mul z n
  rw [hp,sub_self] at eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left hz)

omit [Nonempty K] in
private theorem contDiff_traceValuesGram : ContDiff ℂ ω (traceValuesGram : Values → Matrix K K ℂ) := by
  let entries (v : Values) (i j : K) := v (some (.inl (i,j)))
  have h : ContDiff ℂ ω entries := contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LocalizedTraceVariable K Gen => ℂ)
      (some (.inl (i,j)))).contDiff
  let assemble : (K → K → ℂ) ≃L[ℂ] Matrix K K ℂ :=
    (Matrix.ofLinearEquiv ℂ).toContinuousLinearEquiv
  exact assemble.contDiff.comp h

omit [DecidableEq K] [Nonempty K] in
private theorem contDiff_traceValuesTriple : ContDiff ℂ ω (traceValuesTriple : Values → K → K → K → ℂ) := by
  exact contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => contDiff_pi.mpr fun k =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LocalizedTraceVariable K Gen => ℂ)
      (some (.inr (.inl (i,j,k))))).contDiff

set_option backward.isDefEq.respectTransparency false in
set_option maxSynthPendingDepth 8 in
set_option maxHeartbeats 3600000 in
/-- Near a realized point of a word-frame principal open, every table
satisfying the trace algebra identities is realized by a surface
representation with holomorphically varying matrices. -/
theorem exists_local_surfaceTraceValues_realization
    (base : Rep) (b : Module.Basis K ℂ Mat) (frame : K → FreeMonoid Gen)
    (words : ∀ k, b k = matrixWordValue (representedSurface_matrices base) (frame k)) :
    let v0 := localizedTraceVariableValue (wordTraceData frame (representedSurface_matrices base))
    ∃ lift : Values → Gen → Mat,
      lift v0 = representedSurface_matrices base ∧ AnalyticAt ℂ lift v0 ∧
      ∀ᶠ v in 𝓝 v0, SurfaceTraceTableIdentities frame (Fintype.card ι) v →
        ∃ u : Rep, representedSurface_matrices u = lift v ∧
          localizedTraceVariableValue (wordTraceData frame (representedSurface_matrices u)) = v := by
  let tuple := representedSurface_matrices base
  let d0 := wordTraceData frame tuple
  let v0 : Values := localizedTraceVariableValue d0
  let mult (v : Values) := reconstructBilinearMultiplication b (traceValuesGram v) (traceValuesTriple v)
  let ordinary : Bilin := ContinuousLinearMap.mul ℂ Mat
  let delta (v : Values) := mult v - ordinary
  let pairings (j : Gen) (v : Values) (k : K) := v (some (.inr (.inr (j,k))))
  let gen (v : Values) (j : Gen) := reconstructMatrixFromTraces b (traceValuesGram v) (pairings j v)
  have gramEq : traceValuesGram v0 = wordTraceGram b := by
    change wordTraceGram (matrixWordValue tuple ∘ frame) = _
    rw [show (matrixWordValue tuple ∘ frame) = (b : K → Mat) from funext fun k => (words k).symm]
  have nz : (traceValuesGram v0).det ≠ 0 := by rw [gramEq]; exact wordTraceGram_det_ne_zero b
  have h0 := wordTraceData_reconstructs_reference b frame tuple words
  have delta0 : delta v0 = 0 := sub_eq_zero.mpr h0.1
  have gen0 (j : Gen) : gen v0 j = tuple j := h0.2 j
  have multSmooth : ContDiffAt ℂ ω mult v0 := by
    let data (v : Values) := (traceValuesGram v,traceValuesTriple v)
    let recover (r : Matrix K K ℂ × (K → K → K → ℂ)) :=
      reconstructBilinearMultiplication b r.1 r.2
    have c : AnalyticAt ℂ recover (data v0) := analyticAt_reconstructBilinearMultiplication b _ _ nz
    exact ContDiffAt.comp (f := data) (g := recover) v0 c.contDiffAt
      ((contDiff_traceValuesGram (K := K) (g := g)).contDiffAt.prodMk (contDiff_traceValuesTriple (K := K) (g := g)).contDiffAt)
  have deltaSmooth : ContDiffAt ℂ ω delta v0 := multSmooth.sub contDiffAt_const
  have deltaNear : Tendsto delta (𝓝 v0) (𝓝 0) := by
    rw [← delta0]
    exact deltaSmooth.continuousAt
  have genSmooth (j : Gen) : ContDiffAt ℂ ω (fun v => gen v j) v0 := by
    let data (v : Values) := (traceValuesGram v,pairings j v)
    let recover (r : Matrix K K ℂ × (K → ℂ)) := reconstructMatrixFromTraces b r.1 r.2
    have c : AnalyticAt ℂ recover (data v0) := analyticAt_reconstructMatrixFromTraces b _ _ nz
    have hPair : ContDiff ℂ ω (pairings j) := contDiff_pi.mpr fun k =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LocalizedTraceVariable K Gen => ℂ)
        (some (.inr (.inr (j,k))))).contDiff
    exact ContDiffAt.comp (f := data) (g := recover) v0 c.contDiffAt
      ((contDiff_traceValuesGram (K := K) (g := g)).contDiffAt.prodMk hPair.contDiffAt)
  obtain ⟨repr,repr0,analytic,near⟩ :=
    exists_analytic_matrix_normalization_of_associative (Classical.choice ‹Nonempty ι›)
  let lift (v : Values) (j : Gen) := repr (delta v) (gen v j)
  have lift0 : lift v0 = tuple := by
    funext j
    change repr (delta v0) (gen v0 j) = tuple j
    rw [delta0,repr0,gen0]
  have liftAnalytic : AnalyticAt ℂ lift v0 := by
    apply ContDiffAt.analyticAt
    apply contDiffAt_pi.mpr
    intro j
    let input (v : Values) := (delta v,gen v j)
    have c : AnalyticAt ℂ (fun r : Bilin × Mat => repr r.1 r.2) (input v0) := by
      change AnalyticAt ℂ _ (delta v0,gen v0 j)
      rw [delta0,gen0]
      exact analytic (tuple j)
    exact ContDiffAt.comp (f := input) (g := fun r : Bilin × Mat => repr r.1 r.2) v0 c.contDiffAt
      (deltaSmooth.prodMk (genSmooth j))
  have detOne (j : Gen) : (tuple j).det = 1 :=
    ((exists_representedSurface_iff_matrixEquations tuple).mp ⟨base,fun _ => rfl⟩).1 j
  have isolated : ∀ᶠ v in 𝓝 v0, ∀ j, (lift v j).det ^ Fintype.card ι = 1 → (lift v j).det = 1 := by
    apply eventually_all.2
    intro j
    have c : Tendsto (fun v => (lift v j).det) (𝓝 v0) (𝓝 1) := by
      have cont : Continuous (fun u : Gen → Mat => (u j).det) := (continuous_apply j).matrix_det
      have h := cont.continuousAt.tendsto.comp liftAnalytic.continuousAt.tendsto
      simpa only [lift0,detOne j] using! h
    exact c.eventually (eventually_pow_eq_one_iff _ Fintype.card_ne_zero)
  refine ⟨lift,lift0,liftAnalytic,?_⟩
  filter_upwards [deltaNear.eventually near,isolated] with v hv hDet h
  have product (a c : K → ℂ) : b.equivFun.symm (traceValuesProduct v a c) =
      mult v (b.equivFun.symm a) (b.equivFun.symm c) := by
    unfold traceValuesProduct
    rw [traceValues_inverse_eq h]
    exact traceTableProduct_coordinates b _ (traceValues_det_ne_zero h) _ a c
  have assoc (a c z : Mat) : mult v (mult v a c) z = mult v a (mult v c z) := by
    obtain ⟨a,rfl⟩ := b.equivFun.symm.surjective a
    obtain ⟨c,rfl⟩ := b.equivFun.symm.surjective c
    obtain ⟨z,rfl⟩ := b.equivFun.symm.surjective z
    rw [← product,← product,← product,← product,h.assoc]
  have baseDelta : ordinary + delta v = mult v := by
    change ordinary + (mult v - ordinary) = mult v
    abel
  have hAssoc : ∀ a c z : Mat, (ordinary + delta v) ((ordinary + delta v) a c) z =
      (ordinary + delta v) a ((ordinary + delta v) c z) := by
    rw [baseDelta]
    exact assoc
  obtain ⟨e,eqE,mulE⟩ := hv hAssoc
  let ev := b.equivFun.symm.trans e
  have preserves (a c : K → ℂ) : ev (traceValuesProduct v a c) = ev a * ev c := by
    change e (b.equivFun.symm (traceValuesProduct v a c)) = _
    rw [product,← baseDelta]
    exact mulE _ _
  have generators (j : Gen) : ev (traceValuesGenerator v j) = lift v j := by
    change e (b.equivFun.symm (traceGramSolve (v none) (traceValuesGram v) (pairings j v))) = _
    rw [traceValues_inverse_eq h,traceGramSolve_eq_inverse _ (traceValues_det_ne_zero h)]
    exact eqE (gen v j)
  have det (j : Gen) : (ev (traceValuesGenerator v j)).det = 1 := by
    rw [generators]
    apply hDet j
    rw [← generators,← det_matrixLeftRegularHom ev,
      matrixLeftRegularHom_eq_traceTableLeftMatrix ev _ _ _ preserves]
    exact h.regular_det j
  obtain ⟨u,hu,tableEq⟩ := exists_rep_of_normalizedTraceValues frame h ev preserves det
  exact ⟨u,hu.trans (funext generators),tableEq⟩

/-- A point of the localized trace algebra is determined by its finite
table values. -/
theorem surfaceTraceAlgebraPointValues_injective (b : Module.Basis K ℂ Mat) (frame : K → FreeMonoid Gen) :
    Function.Injective (surfaceTraceAlgebraPointValues b frame) := by
  let A := principalOpenFunctionAlgebra (surfaceTraceFrameDenominator (ι := ι) frame)
  let coords := surfaceTraceTableGenerator b frame
  have mapped : (Algebra.adjoin ℂ (range coords)).map A.val = A := by
    rw [AlgHom.map_adjoin,← range_comp]
    exact (surfaceTracePrincipalOpen_eq_adjoin_traceTable b frame).symm
  have atTop : (⊤ : Subalgebra ℂ A).map A.val = A := by
    rw [Algebra.map_top]
    ext a
    constructor
    · rintro ⟨x,rfl⟩
      exact x.property
    · intro ha
      exact ⟨⟨a,ha⟩,rfl⟩
  have gen : Algebra.adjoin ℂ (range coords) = ⊤ :=
    Subalgebra.map_injective (f := A.val) Subtype.val_injective (mapped.trans atTop.symm)
  intro φ ψ equal
  apply AlgHom.ext_of_adjoin_eq_top gen
  rintro _ ⟨i,rfl⟩
  exact congrFun equal i

/-- Every sufficiently near complex point of the localized trace
algebra is evaluation at an actual determinant-one surface character. -/
theorem exists_local_surfaceTraceAlgebraPoint_realization (base : Rep)
    (b : Module.Basis K ℂ Mat) (frame : K → FreeMonoid Gen)
    (words : ∀ k, b k = matrixWordValue (representedSurface_matrices base) (frame k)) :
    let v0 := localizedTraceVariableValue (wordTraceData frame (representedSurface_matrices base))
    ∃ W : Set Values, IsOpen W ∧ v0 ∈ W ∧
      ∀ φ : principalOpenFunctionAlgebra (surfaceTraceFrameDenominator (ι := ι) frame) →ₐ[ℂ] ℂ,
        surfaceTraceAlgebraPointValues b frame φ ∈ W →
        ∃ q : FunctionPrincipalOpen (surfaceTraceFrameDenominator (ι := ι) frame),
          surfaceTracePrincipalPoint q = φ := by
  obtain ⟨lift,_,_,near⟩ := exists_local_surfaceTraceValues_realization base b frame words
  obtain ⟨W,sub,openW,atW⟩ := mem_nhds_iff.mp near
  refine ⟨W,openW,atW,fun φ hφ => ?_⟩
  have valid := surfaceTraceAlgebraPointValues_identities b frame φ
  obtain ⟨u,_,table⟩ := sub hφ valid
  have hz : (wordTraceData frame (representedSurface_matrices u)).1.1.det ≠ 0 := by
    have eq := congrArg (traceValuesGram (R := ℂ)) table
    change (traceValuesGram (localizedTraceVariableValue (wordTraceData frame (representedSurface_matrices u)))).det ≠ 0
    rw [eq]
    exact traceValues_det_ne_zero valid
  let q : FunctionPrincipalOpen (surfaceTraceFrameDenominator (ι := ι) frame) :=
    ⟨HitchinSlice.orbitMk (G := H) u,by
      rw [surfaceTraceFrameDenominator_apply,representedSurface_traceTable_orbitMk]
      exact hz⟩
  refine ⟨q,surfaceTraceAlgebraPointValues_injective b frame ?_⟩
  simpa only [surfaceTraceAlgebraPointValues_of_evaluation,q,representedSurface_traceTable_orbitMk] using table

end NonlinearHodge.PaperGeometry.RelativeHolonomy
