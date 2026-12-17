import ComplexFiberBundle.Geometry.Hitchin.Variation.HitchinHiggsTypeVariation
import Mathlib.Analysis.Analytic.Constructions

/-! # Graph coordinates under a fixed bundle automorphism -/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace NonlinearHodge.PaperGeometry.HitchinSlice

variable {P N P' N' A : Type*}
  [NormedAddCommGroup P] [NormedSpace ℂ P]
  [NormedAddCommGroup N] [NormedSpace ℂ N] [CompleteSpace N]
  [NormedAddCommGroup P'] [NormedSpace ℂ P']
  [NormedAddCommGroup N'] [NormedSpace ℂ N']
  [NormedAddCommGroup A] [NormedSpace ℂ A]

/-- Parameterization of the antiholomorphic plane by its graph. -/
def beltramiGraph (μ : N →L[ℂ] P) : N →L[ℂ] P × N :=
  μ.prod (ContinuousLinearMap.id ℂ N)

/-- The holomorphic and antiholomorphic coefficients of the image graph. -/
def graphTop (f : P × N →L[ℂ] P' × N') (μ : N →L[ℂ] P) : N →L[ℂ] P' :=
  (ContinuousLinearMap.fst ℂ P' N').comp (f.comp (beltramiGraph μ))

def graphBottom (f : P × N →L[ℂ] P' × N') (μ : N →L[ℂ] P) : N →L[ℂ] N' :=
  (ContinuousLinearMap.snd ℂ P' N').comp (f.comp (beltramiGraph μ))

omit [CompleteSpace N] in
/-- In the complexified reference splitting, the conjugation in the
Beltrami chart makes the antiholomorphic eigenspace the graph of μ. -/
theorem beltramiGraph_eq_negativeEigenspace
    (J shift : (P × N) →L[ℂ] P × N) (μ : N →L[ℂ] P)
    (diagonal : ∀ p n, J (p,n) = (Complex.I • p, -Complex.I • n))
    (negative : ∀ n, shift (0,n) = (μ n,0))
    (unit : IsUnit (1 + shift)) (q : P × N) :
    q ∈ Set.range (beltramiGraph μ) ↔
      ((1 + shift) * J * Ring.inverse (1 + shift)) q = -Complex.I • q := by
  let T := 1 + shift
  let S := Ring.inverse T
  have left : ∀ y, S (T y) = y := DFunLike.congr_fun (Ring.inverse_mul_cancel T unit)
  have right : ∀ y, T (S y) = y := DFunLike.congr_fun (Ring.mul_inverse_cancel T unit)
  have graph' (n : N) : T (0,n) = beltramiGraph μ n := by
    change (0,n) + shift (0,n) = (μ n,n)
    rw [negative]
    simp
  change q ∈ Set.range (beltramiGraph μ) ↔ T (J (S q)) = -Complex.I • q
  constructor
  · rintro ⟨n,rfl⟩
    rw [← graph', left, show J (0,n) = (-Complex.I : ℂ) • ((0,n) : P × N) by
      simp [diagonal], map_smul]
  · intro h
    have hw : J (S q) = -Complex.I • S q := by
      have eq := congrArg S h
      simpa only [left, map_smul] using eq
    let w := S q
    have first : Complex.I • w.1 = -Complex.I • w.1 := by
      have eq := congrArg Prod.fst hw
      change (J (w.1,w.2)).1 = (-Complex.I : ℂ) • w.1 at eq
      simpa only [diagonal] using eq
    have hi : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    have zero : (2 * Complex.I) • w.1 = 0 := by
      rw [show (2 * Complex.I : ℂ) = Complex.I + Complex.I by ring, add_smul]
      calc
        _ = (-Complex.I) • w.1 + Complex.I • w.1 := congrArg (· + Complex.I • w.1) first
        _ = 0 := by rw [neg_smul, neg_add_cancel]
    have fstZero := (smul_eq_zero.mp zero).resolve_left hi
    refine ⟨w.2, ?_⟩
    rw [← graph', show ((0,w.2) : P × N) = w from Prod.ext fstZero.symm rfl]
    exact right q

/-- The transformed graph coordinate, on the open set where the
projection onto the target antiholomorphic plane is invertible. -/
def transformedGraph (f : P × N →L[ℂ] P' × N') (e : N ≃L[ℂ] N')
    (μ : N →L[ℂ] P) : N' →L[ℂ] P' :=
  (graphTop f μ).comp ((Ring.inverse (e.symm.toContinuousLinearMap.comp (graphBottom f μ))).comp
    e.symm.toContinuousLinearMap)

omit [CompleteSpace N] in
/-- The new graph parameterizes the image of the old graph. -/
theorem transformedGraph_parametrizes (f : P × N →L[ℂ] P' × N') (e : N ≃L[ℂ] N')
    {μ : N →L[ℂ] P}
    (h : IsUnit (e.symm.toContinuousLinearMap.comp (graphBottom f μ))) (w : N) :
    beltramiGraph (transformedGraph f e μ) (graphBottom f μ w) = f (beltramiGraph μ w) := by
  have unitEq : Ring.inverse (e.symm.toContinuousLinearMap.comp (graphBottom f μ)) *
      e.symm.toContinuousLinearMap.comp (graphBottom f μ) = 1 := Ring.inverse_mul_cancel _ h
  have inverseEq : Ring.inverse (e.symm.toContinuousLinearMap.comp (graphBottom f μ))
      (e.symm (graphBottom f μ w)) = w := DFunLike.congr_fun unitEq w
  apply Prod.ext
  · change graphTop f μ (Ring.inverse (e.symm.toContinuousLinearMap.comp (graphBottom f μ))
      (e.symm (graphBottom f μ w))) = (f (beltramiGraph μ w)).1
    rw [inverseEq]
    rfl
  · rfl

/-- The Beltrami coordinate of an image graph is holomorphic where
the denominator is invertible. -/
theorem transformedGraph_analyticAt (f : P × N →L[ℂ] P' × N') (e : N ≃L[ℂ] N')
    {μ : N →L[ℂ] P}
    (h : IsUnit (e.symm.toContinuousLinearMap.comp (graphBottom f μ))) :
    AnalyticAt ℂ (transformedGraph f e) μ := by
  have graph : ContDiffAt ℂ ω beltramiGraph μ := by
    have eq : beltramiGraph = fun ν : N →L[ℂ] P =>
        (ContinuousLinearMap.inl ℂ P N).comp ν + ContinuousLinearMap.inr ℂ P N := by
      funext ν
      apply ContinuousLinearMap.ext
      intro w
      simp [beltramiGraph]
    rw [eq]
    exact (contDiffAt_const.clm_comp contDiffAt_id).add contDiffAt_const
  have top : ContDiffAt ℂ ω (graphTop f) μ := by
    unfold graphTop
    exact contDiffAt_const.clm_comp (contDiffAt_const.clm_comp graph)
  have bottom : ContDiffAt ℂ ω (fun ν => e.symm.toContinuousLinearMap.comp (graphBottom f ν)) μ := by
    unfold graphBottom
    exact contDiffAt_const.clm_comp (contDiffAt_const.clm_comp (contDiffAt_const.clm_comp graph))
  have inverse : ContDiffAt ℂ ω Ring.inverse
      (e.symm.toContinuousLinearMap.comp (graphBottom f μ)) :=
    (analyticOnNhd_inverse _ h).contDiffAt
  have invNear : ContDiffAt ℂ ω
      (fun ν => Ring.inverse (e.symm.toContinuousLinearMap.comp (graphBottom f ν))) μ :=
    (AnalyticAt.fun_comp (f := fun ν : N →L[ℂ] P =>
      e.symm.toContinuousLinearMap.comp (graphBottom f ν))
      (g := (Ring.inverse : (N →L[ℂ] N) → N →L[ℂ] N))
      inverse.analyticAt bottom.analyticAt).contDiffAt
  have action : ContDiffAt ℂ ω (transformedGraph f e) μ :=
    top.clm_comp (invNear.clm_comp contDiffAt_const)
  exact action.analyticAt

/-- The Higgs form reconstructed from its holomorphic-direction
coefficient. It annihilates the antiholomorphic plane. -/
def graphHiggs (μ : N →L[ℂ] P) (φ : P →L[ℂ] A) : P × N →L[ℂ] A :=
  φ.comp (ContinuousLinearMap.fst ℂ P N - μ.comp (ContinuousLinearMap.snd ℂ P N))

omit [CompleteSpace N] in
@[simp] theorem graphHiggs_graph (μ : N →L[ℂ] P) (φ : P →L[ℂ] A) (w : N) :
    graphHiggs μ φ (beltramiGraph μ w) = 0 := by
  change φ (μ w - μ w) = 0
  rw [sub_self, map_zero]

omit [CompleteSpace N] in
/-- The Higgs formula φ composed with 1 minus the Beltrami shift is
the graph Higgs form in the complexified reference splitting. -/
theorem beltramiHiggs_eq_graphHiggs (shift : (P × N) →L[ℂ] P × N)
    (μ : N →L[ℂ] P) (φ : P →L[ℂ] A)
    (positive : ∀ p, (shift (p,0)).1 = 0)
    (negative : ∀ n, (shift (0,n)).1 = μ n) :
    (φ.comp (ContinuousLinearMap.fst ℂ P N)).comp (1 - shift) = graphHiggs μ φ := by
  apply ContinuousLinearMap.ext
  intro q
  have shiftFirst : (shift q).1 = μ q.2 := by
    have split : ((q.1,0) : P × N) + (0,q.2) = q := by simp
    calc
      _ = (shift (q.1,0)).1 + (shift (0,q.2)).1 := by rw [← Prod.fst_add, ← map_add, split]
      _ = _ := by rw [positive, negative, zero_add]
  change φ (q.1 - (shift q).1) = φ (q.1 - μ q.2)
  rw [shiftFirst]

/-- The new Higgs coefficient is the restriction of the transported
form to the target holomorphic-direction reference plane. -/
def transformedGraphHiggs (back : P' × N' →L[ℂ] P × N) :
    (N →L[ℂ] P) × (P →L[ℂ] A) → (P' →L[ℂ] A) :=
  fun p => ((graphHiggs p.1 p.2).comp back).comp (ContinuousLinearMap.inl ℂ P' N')

omit [CompleteSpace N] in
theorem transformedGraphHiggs_analyticAt (back : P' × N' →L[ℂ] P × N)
    (p : (N →L[ℂ] P) × (P →L[ℂ] A)) :
    AnalyticAt ℂ (transformedGraphHiggs back) p := by
  suffices ContDiffAt ℂ ω (transformedGraphHiggs back) p from this.analyticAt
  unfold transformedGraphHiggs graphHiggs
  exact ((contDiffAt_snd.clm_comp (contDiffAt_const.sub
    (contDiffAt_fst.clm_comp contDiffAt_const))).clm_comp contDiffAt_const).clm_comp contDiffAt_const

omit [CompleteSpace N] in
/-- In the transformed splitting, the Higgs form is exactly the
pulled-back form. In particular its graph annihilator is preserved. -/
theorem graphHiggs_transform_eq
    (f : (P × N) ≃L[ℂ] (P' × N')) (e : N ≃L[ℂ] N')
    {μ : N →L[ℂ] P} (φ : P →L[ℂ] A)
    (h : IsUnit (e.symm.toContinuousLinearMap.comp (graphBottom f.toContinuousLinearMap μ))) :
    graphHiggs (transformedGraph f.toContinuousLinearMap e μ)
        (transformedGraphHiggs f.symm.toContinuousLinearMap (μ,φ)) =
      (graphHiggs μ φ).comp f.symm.toContinuousLinearMap := by
  let denominator := e.symm.toContinuousLinearMap.comp (graphBottom f.toContinuousLinearMap μ)
  have onto (n : N') : ∃ w, graphBottom f.toContinuousLinearMap μ w = n := by
    refine ⟨Ring.inverse denominator (e.symm n), e.symm.injective ?_⟩
    exact DFunLike.congr_fun (Ring.mul_inverse_cancel denominator h) (e.symm n)
  let ν := transformedGraph f.toContinuousLinearMap e μ
  let H := (graphHiggs μ φ).comp f.symm.toContinuousLinearMap
  have vanishes (n : N') : H (beltramiGraph ν n) = 0 := by
    obtain ⟨w,rfl⟩ := onto n
    rw [show ν = transformedGraph f.toContinuousLinearMap e μ from rfl,
      transformedGraph_parametrizes _ e h w]
    exact (congrArg (graphHiggs μ φ) (f.symm_apply_apply (beltramiGraph μ w))).trans
      (graphHiggs_graph μ φ w)
  apply ContinuousLinearMap.ext
  intro q
  have decomposition : ((q.1 - ν q.2,0) : P' × N') + beltramiGraph ν q.2 = q := by
    simp [beltramiGraph, Prod.mk.eta]
  change H (q.1 - ν q.2,0) = H q
  calc
    _ = H ((q.1 - ν q.2,0) + beltramiGraph ν q.2) := by rw [map_add, vanishes, add_zero]
    _ = _ := congrArg H decomposition

/-- A fixed automorphism acts holomorphically on the complex structure
and Higgs coordinates of the local graph chart. -/
theorem fixedAutomorphism_graph_analyticAt
    (f : (P × N) ≃L[ℂ] (P' × N')) (e : N ≃L[ℂ] N')
    (p : (N →L[ℂ] P) × (P →L[ℂ] A))
    (h : IsUnit (e.symm.toContinuousLinearMap.comp (graphBottom f.toContinuousLinearMap p.1))) :
    AnalyticAt ℂ (fun q : (N →L[ℂ] P) × (P →L[ℂ] A) =>
      (transformedGraph f.toContinuousLinearMap e q.1,
        transformedGraphHiggs f.symm.toContinuousLinearMap q)) p :=
  ((transformedGraph_analyticAt f.toContinuousLinearMap e h).fun_comp analyticAt_fst).prod
    (transformedGraphHiggs_analyticAt f.symm.toContinuousLinearMap p)

end NonlinearHodge.PaperGeometry.HitchinSlice