import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalOrbitFlow
import ComplexFiberBundle.Geometry.HodgeVariation.RelativeHiggsJets

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect

variable {E P S G ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace P] [T2Space P]
  [TopologicalSpace S] [CompactSpace S]
  {B F Z : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup Z] [NormedSpace ℂ Z]

variable (A : Atlas P E S G ι)

/-- In a fixed real product chart the total complex structure has block
matrix (i,0; K,J), because the projection is holomorphic. -/
def total (K : ι → B × E → B →L[ℝ] E) (J : ι → B × E → E →L[ℝ] E)
    (i : ι) (p w : B × E) : B × E :=
  (Complex.I • w.1, K i p w.1 + J i p w.2)

def orbitField (K : ι → B × E → B →L[ℝ] E) (b v : B) (i : ι) (x : E) :=
  K i (b,x) v

def tangentChange (i j : ι) (x : E) (w : B × E) : B × E :=
  (w.1, fderiv ℝ ((A.c j) ∘ (A.c i).symm) x w.2)


/-- A genuine holomorphic submersion coordinate neighborhood with local inverse.
All directions use the same z and a on the same open set. -/
structure AdaptedChart (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (K : ι → B × E → B →L[ℝ] E) (J : ι → B × E → E →L[ℝ] E)
    (Φ : ι → B × E → E →L[ℝ] Z) (i : ι) (p : B × E) where
  chart : OpenPartialHomeomorph (B × E) (B × F)
  mem : p ∈ chart.source
  first : ∀ q ∈ chart.source, (chart q).1 = q.1
  smooth : ContDiffOn ℝ ∞ chart chart.source
  inverseSmooth : ContDiffOn ℝ ∞ chart.symm chart.target
  complexStructure : ∀ q ∈ chart.source, ∀ w,
    fderiv ℝ chart q (total K J i q w) = Complex.I • fderiv ℝ chart q w
  a : B × F → F →L[ℂ] Z
  hol : DifferentiableOn ℂ a chart.target
  relativeForm : ∀ q ∈ chart.source, ∀ u,
    Φ i q u = a (chart q) ((fderiv ℝ chart q (0,u)).2)

/-- Real product coordinates on U × P, including the actual tensor overlap laws.
A stronger theorem works for any holomorphic relative form. Its proof does not
need G-basicness or the Ad transformation of the form. -/
structure HolomorphicPair (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (U : Set B) (K : ι → B × E → B →L[ℝ] E) (J : ι → B × E → E →L[ℝ] E)
    (Φ : ι → B × E → E →L[ℝ] Z) : Prop where
  op : IsOpen U
  smooth : ∀ b ∈ U, ∀ i x, x ∈ (A.c i).target →
    ContDiffAt ℝ ∞ (K i) (b,x) ∧ ContDiffAt ℝ ∞ (J i) (b,x) ∧ ContDiffAt ℝ ∞ (Φ i) (b,x)
  transition : ∀ b ∈ U, ∀ i j x, x ∈ (A.c i).target → (A.c i).symm x ∈ (A.c j).source →
    ∀ w, tangentChange A i j x (total K J i (b,x) w) =
      total K J j (b,A.c j ((A.c i).symm x)) (tangentChange A i j x w)
  formOverlap : ∀ b ∈ U, ∀ i j x, x ∈ (A.c i).target → (A.c i).symm x ∈ (A.c j).source →
    ∀ u, Φ i (b,x) u =
      Φ j (b,A.c j ((A.c i).symm x)) (fderiv ℝ ((A.c j) ∘ (A.c i).symm) x u)
  rightHolomorphic : ∀ b ∈ U, ∀ i g x, x ∈ (A.c i).target → ∀ w,
    total K J (A.tr i g) (b,x) w = total K J i (b,x) w
  coordinates : ∀ b ∈ U, ∀ i x, x ∈ (A.c i).target →
    ∃ C : AdaptedChart F K J Φ i (b,x), C.chart.source ⊆ U ×ˢ (A.c i).target

variable {A} {U : Set B} {K : ι → B × E → B →L[ℝ] E}
  {J : ι → B × E → E →L[ℝ] E} {Φ : ι → B × E → E →L[ℝ] Z}
  {i : ι} {b : B} {x : E}

namespace AdaptedChart
omit [FiniteDimensional ℝ E]

variable (C : AdaptedChart F K J Φ i (b,x))

def z (q : B × E) := (C.chart q).2

lemma injective : Function.Injective (fderiv ℝ C.chart (b,x)) := by
  have hd := (C.smooth.contDiffAt (C.chart.open_source.mem_nhds C.mem)).differentiableAt
    (by simp)
  have he := (C.inverseSmooth.contDiffAt (C.chart.open_target.mem_nhds
    (C.chart.map_source C.mem))).differentiableAt (by simp)
  have d := he.hasFDerivAt.comp (b,x) hd.hasFDerivAt
  have idD := hasFDerivAt_id (𝕜 := ℝ) (b,x)
  have e := d.unique (idD.congr_of_eventuallyEq (by
    filter_upwards [C.chart.open_source.mem_nhds C.mem] with q hq
    exact C.chart.left_inv hq))
  intro u w hu
  have l := DFunLike.congr_fun e u
  have r := DFunLike.congr_fun e w
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,hu] at l r
  exact l.symm.trans r

include C in
lemma square (w : B × E) :
    total K J i (b,x) (total K J i (b,x) w) = -w := by
  apply C.injective
  rw [C.complexStructure _ C.mem,C.complexStructure _ C.mem,smul_smul,
    Complex.I_mul_I, neg_one_smul,map_neg]

lemma components {q : B × E} (hq : q ∈ C.chart.source) (w : B × E) :
    fderiv ℝ C.chart q w = (w.1, fderiv ℝ C.z q w) := by
  have hd := (C.smooth.contDiffAt (C.chart.open_source.mem_nhds hq)).differentiableAt
    (by simp)
  have d1 := (ContinuousLinearMap.fst ℝ B F).hasFDerivAt.comp q hd.hasFDerivAt
  have d2 := (ContinuousLinearMap.snd ℝ B F).hasFDerivAt.comp q hd.hasFDerivAt
  have e := d1.unique ((ContinuousLinearMap.fst ℝ B E).hasFDerivAt.congr_of_eventuallyEq (by
    filter_upwards [C.chart.open_source.mem_nhds hq] with p hp
    exact C.first p hp))
  have ez : fderiv ℝ C.z q = _ := d2.fderiv
  rw [ez]
  exact Prod.ext (DFunLike.congr_fun e w) rfl

lemma verticalInjective : Function.Injective (slope C.z (b,x)) := by
  intro u w h
  have eq : ((0 : B),u) = (0,w) := by
    apply C.injective
    rw [C.components C.mem,C.components C.mem]
    exact Prod.ext rfl h
  exact congrArg Prod.snd eq

lemma verticalComplex {q : B × E} (hq : q ∈ C.chart.source) (w : B × E) :
    fderiv ℝ C.z q (total K J i q w) = Complex.I • fderiv ℝ C.z q w := by
  have he := C.complexStructure q hq w
  rw [C.components hq,C.components hq] at he
  exact congrArg Prod.snd he

lemma toAdapted (v : B) :
    Adapted (J i) (Φ i) b x v (orbitField K b v i) C.z C.a := by
  have hn := C.chart.open_source.mem_nhds C.mem
  refine ⟨contDiffAt_snd.comp (b,x) (C.smooth.contDiffAt hn),
    C.verticalInjective,?_,?_,?_⟩
  · have h := C.hol.differentiableAt (C.chart.open_target.mem_nhds (C.chart.map_source C.mem))
    have e : (b,C.z (b,x)) = C.chart (b,x) := Prod.ext (C.first _ C.mem).symm rfl
    rwa [e]
  · have hc : ContinuousAt (fun y => (b,y)) x := by fun_prop
    filter_upwards [hc.preimage_mem_nhds hn] with y hy
    simpa [total,orbitField] using C.verticalComplex (q := (b,y)) hy (v,0)
  · filter_upwards [hn] with q hq u
    constructor
    · simpa [total,slope] using C.verticalComplex hq (0,u)
    · have e := C.relativeForm q hq u
      rw [C.components hq] at e
      have ec : C.chart q = (q.1,C.z q) := Prod.ext (C.first q hq) rfl
      rw [ec] at e
      exact e

end AdaptedChart

/-- Differentiating overlaps in base coordinates holds the real P coordinates
fixed, so both components of the defect glue to one tensor pair. -/
def Glues (A : Atlas P E S G ι)
    (J : ι → B × E → E →L[ℝ] E) (Φ : ι → B × E → E →L[ℝ] Z)
    (b v : B) : Prop :=
  ∀ i j x, x ∈ (A.c i).target → (A.c i).symm x ∈ (A.c j).source →
    ∀ u, let d := fderiv ℝ ((A.c j) ∘ (A.c i).symm) x
         let y := A.c j ((A.c i).symm x)
         let c := defect (J i) (Φ i) b x v u
         defect (J j) (Φ j) b y v (d u) = (d c.1,c.2)

set_option maxHeartbeats 2400000
omit [FiniteDimensional ℝ E] [T2Space P] [CompactSpace S] in
lemma glued (h : HolomorphicPair A F U K J Φ) (hb : b ∈ U) (v : B) :
    Glues A J Φ b v := by
  intro i j x hx hy u
  let y := A.c j ((A.c i).symm x)
  let d := fderiv ℝ ((A.c j) ∘ (A.c i).symm) x
  have tr (b' : B) (hb' : b' ∈ U) (w : E) :
      d (J i (b',x) w) = J j (b',y) (d w) := by
    have e := congrArg Prod.snd (h.transition b' hb' i j x hx hy (0,w))
    simpa [d,y,tangentChange,total] using e
  have si := h.smooth b hb i x hx
  have sj := h.smooth b hb j y ((A.c j).map_source hy)
  have ev (w : B) : ∀ᶠ t in 𝓝 (0 : ℝ), line b w t ∈ U :=
    (along b w).continuousAt.preimage_mem_nhds (h.op.mem_nhds (by rwa [line_zero]))
  have deJ (w : B) : fderiv ℝ (J j) (b,y) (w,0) (d u) =
      d (fderiv ℝ (J i) (b,x) (w,0) u) := by
    have L := (dline (sj.2.1.differentiableAt (by simp)) (w,0)).clm_apply (hasDerivAt_const (0 : ℝ) (d u))
    simp only [line,Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero,map_zero] at L
    have R := d.hasFDerivAt.comp_hasDerivAt 0 ((dline (si.2.1.differentiableAt (by simp)) (w,0)).clm_apply (hasDerivAt_const (0 : ℝ) u))
    simp only [line,Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero,map_zero] at R
    exact L.unique (R.congr_of_eventuallyEq ((ev w).mono fun t ht => (tr _ ht u).symm))
  have deP (w : B) : fderiv ℝ (Φ j) (b,y) (w,0) (d u) =
      fderiv ℝ (Φ i) (b,x) (w,0) u := by
    have L := (dline (sj.2.2.differentiableAt (by simp)) (w,0)).clm_apply (hasDerivAt_const (0 : ℝ) (d u))
    simp only [line,Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero,map_zero] at L
    have R := (dline (si.2.2.differentiableAt (by simp)) (w,0)).clm_apply (hasDerivAt_const (0 : ℝ) u)
    simp only [line,Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero,map_zero] at R
    exact L.unique (R.congr_of_eventuallyEq ((ev w).mono fun t ht =>
      (h.formOverlap _ ht i j x hx hy u).symm))
  change defect (J j) (Φ j) b y v (d u) = (d (defect (J i) (Φ i) b x v u).1,
    (defect (J i) (Φ i) b x v u).2)
  simp only [defect,deJ,deP,map_sub,tr _ hb]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
