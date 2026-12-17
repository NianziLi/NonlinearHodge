import ComplexFiberBundle.Geometry.DolbeaultOperators.MixedBracketCalculus

noncomputable section
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000
open Filter Topology
open scoped Manifold ContDiff TensorProduct
open Complex (I I_mul_I)
open NonlinearHodge NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ComplexConnections
open NzLean.ComplexGeometry.AdaptedLifts
namespace NzLean.ComplexGeometry.MixedBracketTensor
universe u v
variable {n m : ℕ}

section LocalTensor

variable {d : TVec n m → QOp n m} {p : TVec n m}
  {A Y : TVec n m → Tang n m}

lemma smooth_standard (hd : CoeffSmooth d p) (b : Base01 n) :
    FieldSmooth (fun t => standardLift (d t) b) p := by
  constructor
  · have hb : ContDiffAt ℝ ∞ (fun _ : TVec n m => ofConj b) p := contDiffAt_const
    exact hd.clm_apply hb
  · change ContDiffAt ℝ ∞ (fun _ : TVec n m => (ofConj b, (0 : BVec m))) p
    exact contDiffAt_const

def diffColumn (d : TVec n m → QOp n m) (p : TVec n m) (b : Base01 n) :
    TVec n m →L[ℝ] TVec n m :=
  fderiv ℝ (fun t => (standardLift (d t) b).1) p

lemma diffColumn_apply (hd : CoeffSmooth d p) (b : Base01 n) (w : TVec n m) :
    diffColumn d p b w = fderiv ℝ (fun t => coefficient (d t)) p w (ofConj b) := by
  have hb : ContDiffAt ℝ ∞ (fun _ : TVec n m => ofConj b) p := contDiffAt_const
  change fderiv ℝ (fun t => coefficient (d t) (ofConj b)) p w = _
  rw [eval_derivative hd hb w, fixed_derivative, ContinuousLinearMap.zero_apply,
    map_zero, add_zero]

lemma diffColumn_add (hd : CoeffSmooth d p) (b c : Base01 n) :
    diffColumn d p (b + c) = diffColumn d p b + diffColumn d p c := by
  have e : (fun t => (standardLift (d t) (b + c)).1) =
      (fun t => (standardLift (d t) b).1 + (standardLift (d t) c).1) := by
    funext t
    rw [map_add] <;> rfl
  unfold diffColumn
  rw [e]
  exact (((smooth_standard hd b).1.differentiableAt (by simp)).hasFDerivAt.add
    ((smooth_standard hd c).1.differentiableAt (by simp)).hasFDerivAt).fderiv

lemma diffColumn_smul (hd : CoeffSmooth d p) (c : ℂ) (b : Base01 n) :
    diffColumn d p (c • b) = c • diffColumn d p b := by
  have e : (fun t => (standardLift (d t) (c • b)).1) =
      (fun t => c • (standardLift (d t) b).1) := by
    funext t
    rw [map_smul] <;> rfl
  unfold diffColumn
  rw [e]
  exact (((smooth_standard hd b).1.differentiableAt (by simp)).hasFDerivAt.const_smul c).fderiv

lemma base_derivative (hy : FieldSmooth Y p) (w : TVec n m) :
    fderiv ℝ (fun t => (ofConj (Y t).2).1) p w =
      (fderiv ℝ (fun t => ofConj (Y t).2) p w).1 := by
  let K := ContinuousLinearMap.fst ℝ (BVec n) (BVec m)
  exact DFunLike.congr_fun (K.hasFDerivAt.comp p
    (hy.2.differentiableAt (by simp)).hasFDerivAt).fderiv w

/-- In an adapted chart the vertical barred fields have only the last
barred coordinates. Differentiation preserves these two zero components. -/
lemma dReal_vertical (ha : FieldSmooth A p)
    (hv : ∀ᶠ t in 𝓝 p, A t ∈ vertical n m) (w : TVec n m) :
    dRealField A p w ∈ vertical n m := by
  have e₁ : (fun t => (A t).1) =ᶠ[𝓝 p] (fun _ => (0 : TVec n m)) :=
    hv.mono fun t ht => ((mem_vertical (A t)).mp ht).1
  have e₂ : (fun t => (ofConj (A t).2).1) =ᶠ[𝓝 p] (fun _ => (0 : BVec n)) :=
    hv.mono fun t ht => congrArg (fun b : Base01 n => ofConj b)
      ((mem_vertical (A t)).mp ht).2
  rw [mem_vertical]
  constructor
  · change fderiv ℝ (fun t => (A t).1) p w = 0
    rw [e₁.fderiv_eq, fixed_derivative] <;> rfl
  · change toConj ((fderiv ℝ (fun t => ofConj (A t).2) p w).1) = 0
    rw [← base_derivative ha w, e₂.fderiv_eq, fixed_derivative] <;> rfl

lemma dField_vertical (ha : FieldSmooth A p)
    (hv : ∀ᶠ t in 𝓝 p, A t ∈ vertical n m) (z : Tang n m) :
    dField A p z ∈ vertical n m :=
  (vertical n m).add_mem (dReal_vertical ha hv (realC z))
    ((vertical n m).smul_mem I (dReal_vertical ha hv (imagC z)))

lemma vertical_involutive (ha : FieldSmooth A p) (hy : FieldSmooth Y p)
    (hv : ∀ᶠ t in 𝓝 p, A t ∈ vertical n m)
    (hw : ∀ᶠ t in 𝓝 p, Y t ∈ vertical n m) : lieC A Y p ∈ vertical n m :=
  (vertical n m).sub_mem (dField_vertical hy hw (A p))
    (dField_vertical ha hv (Y p))

/-- Differentiate the graph equation. The product-rule term involving
the derivative of the base coefficient lies in the plane and dies in qD. -/
lemma q_dRealField (hd : CoeffSmooth d p) (hy : FieldSmooth Y p)
    (he : ∀ᶠ t in 𝓝 p, Y t ∈ plane (d t)) (w : TVec n m) :
    qD (d p) (dRealField Y p w) =
      qD (d p) (frontIn (diffColumn d p (barProj (Y p)) w)) := by
  have e : (fun t => (Y t).1) =ᶠ[𝓝 p]
      (fun t => coefficient (d t) ((ofConj (Y t).2).1)) :=
    he.mono fun t ht => (mem_plane (d t) (Y t)).mp ht
  have hb : ContDiffAt ℝ ∞ (fun t => (ofConj (Y t).2).1) p := hy.2.fst
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply quotient_zero
  rw [mem_plane]
  change fderiv ℝ (fun t => (Y t).1) p w - diffColumn d p (barProj (Y p)) w =
    coefficient (d p) ((fderiv ℝ (fun t => ofConj (Y t).2) p w - (0 : TVec n m)).1)
  rw [e.fderiv_eq, eval_derivative hd hb w, base_derivative hy w,
    diffColumn_apply hd, sub_zero]
  rw [show ofConj (barProj (Y p)) = (ofConj (Y p).2).1 from rfl]
  abel

lemma q_dField (hd : CoeffSmooth d p) (hy : FieldSmooth Y p)
    (he : ∀ᶠ t in 𝓝 p, Y t ∈ plane (d t)) (a : Tang n m) :
    qD (d p) (dField Y p a) =
      qD (d p) (frontIn (complexAction (diffColumn d p (barProj (Y p))) a)) := by
  simp only [dField, complexAction_apply, map_add, map_smul, q_dRealField hd hy he]

/-- Both slots are complex-linear. The first slot is the complexification
of the real differential and the second is the differentiated lift column. -/
def columns (hd : CoeffSmooth d p) :
    vertical n m →ₗ[ℂ] Base01 n →ₗ[ℂ] TVec n m where
  toFun a :=
    { toFun := fun b => complexAction (diffColumn d p b) a.1
      map_add' := by
        intro b c
        change complexAction (diffColumn d p (b + c)) a.1 =
          complexAction (diffColumn d p b) a.1 + complexAction (diffColumn d p c) a.1
        rw [diffColumn_add hd]
        simp only [complexAction_apply, ContinuousLinearMap.add_apply, smul_add]
        abel
      map_smul' := by
        intro c b
        change complexAction (diffColumn d p (c • b)) a.1 =
          c • complexAction (diffColumn d p b) a.1
        rw [diffColumn_smul hd]
        simp only [complexAction_apply, ContinuousLinearMap.smul_apply, smul_add]
        rw [smul_comm I c] }
  map_add' := by
    intro a a'
    apply LinearMap.ext
    intro b
    exact map_add (complexAction (diffColumn d p b)) a.1 a'.1
  map_smul' := by
    intro c a
    apply LinearMap.ext
    intro b
    exact map_smul (complexAction (diffColumn d p b)) c a.1

/-- The normal value depends only on A(p) and the projection of Y(p).
This proves tensoriality for arbitrary smooth coefficient functions. -/
lemma local_formula (hd : CoeffSmooth d p) (e : QOp n m) (hp : d p = e)
    (ha : FieldSmooth A p) (hy : FieldSmooth Y p)
    (hv : ∀ᶠ t in 𝓝 p, A t ∈ vertical n m)
    (he : ∀ᶠ t in 𝓝 p, Y t ∈ plane (d t)) :
    qD e (frontIn (TensorProduct.lift (columns hd)
      ((⟨A p, hv.self_of_nhds⟩ : vertical n m) ⊗ₜ[ℂ] barProj (Y p)))) =
      qD e (lieC A Y p) := by
  subst e
  rw [lieC, map_sub, q_dField hd hy he,
    quotient_zero (vertical_plane (d p) (dField_vertical ha hv (Y p))),
    sub_zero, TensorProduct.lift.tmul] <;> rfl

lemma lift_independence {Y' : TVec n m → Tang n m}
    (hd : CoeffSmooth d p) (ha : FieldSmooth A p)
    (hy : FieldSmooth Y p) (hy' : FieldSmooth Y' p)
    (hv : ∀ᶠ t in 𝓝 p, A t ∈ vertical n m)
    (he : ∀ᶠ t in 𝓝 p, Y t ∈ plane (d t))
    (he' : ∀ᶠ t in 𝓝 p, Y' t ∈ plane (d t))
    (hb : barProj (Y p) = barProj (Y' p)) :
    qD (d p) (lieC A Y p) = qD (d p) (lieC A Y' p) := by
  rw [← local_formula hd (d p) rfl ha hy hv he,
    ← local_formula hd (d p) rfl ha hy' hv he', hb]

end LocalTensor

/- A real Jacobian of an adapted coordinate change restricts to a complex
linear map on the tangent to the fibers. -/

def FiberLinear (K : TVec n m →L[ℝ] TVec n m) : Prop :=
  ∀ w : TVec n m, w.1 = 0 → (K w).1 = 0 ∧ K (I • w) = I • K w

lemma push_vertical {K : TVec n m →L[ℝ] TVec n m} (hk : FiberLinear K)
    {z : Tang n m} (hz : z ∈ vertical n m) : push K z ∈ vertical n m := by
  obtain ⟨h₁,h₂⟩ := (mem_vertical z).mp hz
  have hb : (ofConj z.2).1 = 0 := congrArg (fun b : Base01 n => ofConj b) h₂
  have hr : (realC z).1 = 0 := by
    change (2 : ℝ)⁻¹ • (z.1.1 + (ofConj z.2).1) = 0
    rw [h₁, hb]
    change (2 : ℝ)⁻¹ • ((0 : BVec n) + 0) = 0
    rw [add_zero, smul_zero]
  have hi : imagC z = I • realC z := by
    rw [imagC_formula, realC_formula, h₁, smul_zero, zero_add, zero_add, smul_comm]
  have h := hk (realC z) hr
  rw [mem_vertical]
  constructor
  · rw [(recover (push K z)).1, real_push, imag_push, hi, h.2,
      smul_smul, I_mul_I, neg_one_smul, add_neg_cancel]
  · have e : (ofConj (push K z).2).1 = 0 := by
      rw [(recover (push K z)).2, real_push, imag_push, hi, h.2]
      change (K (realC z)).1 - I • (I • (K (realC z)).1) = 0
      rw [h.1, smul_zero, smul_zero, sub_zero]
    exact congrArg (fun b : BVec n => toConj b) e

/-- The transported base vector can be read from any inducing lift. -/
lemma push_base {K : TVec n m →L[ℝ] TVec n m} (hk : FiberLinear K)
    {d : QOp n m} {z : Tang n m} (hz : z ∈ plane d) :
    barProj (push K (standardLift d (barProj z))) = barProj (push K z) := by
  have hv := (plane_iff_representative (standard_represents d) z).mp hz
  have h := ((mem_vertical _).mp (push_vertical hk hv)).2
  rw [map_sub, map_sub] at h
  exact (sub_eq_zero.mp h).symm

section Geometry

variable {X : Type u} {S : Type v} [TopologicalSpace X] [TopologicalSpace S]

def coordChange (t : X → OpenPartialHomeomorph X (TVec n m)) (i j : X)
    (p : TVec n m) : TVec n m := t j ((t i).symm p)

def coordJac (t : X → OpenPartialHomeomorph X (TVec n m)) (i j x : X) :
    TVec n m →L[ℝ] TVec n m := fderiv ℝ (coordChange t i j) (t i x)

/-- An adapted atlas for the bundle, indexed by its chart centers.
The first coordinate is the bundle map in base coordinates. Smooth real
changes and holomorphic changes along the fibers are the atlas conditions.
Only the local bundle structure is needed for this result. -/
structure Frames (n m : ℕ) (f : X → S) [ChartedSpace (BVec n) S]
    [IsManifold 𝓘(ℂ, BVec n) ∞ S] where
  t : X → OpenPartialHomeomorph X (TVec n m)
  center : ∀ x, x ∈ (t x).source
  projects : ∀ i x, x ∈ (t i).source →
    f x ∈ (chartAt (BVec n) (f i)).source ∧
    (t i x).1 = chartAt (BVec n) (f i) (f x)
  smooth : ∀ i j x, x ∈ (t i).source → x ∈ (t j).source →
    ContDiffAt ℝ ∞ (coordChange t i j) (t i x)
  fiber : ∀ i j x, x ∈ (t i).source → x ∈ (t j).source →
    FiberLinear (coordJac t i j x)

variable [ChartedSpace (BVec n) S] [IsManifold 𝓘(ℂ, BVec n) ∞ S]
  {f : X → S}

def chartOp (C : Frames n m f) (D : X → X → QOp n m) (i : X)
    (p : TVec n m) : QOp n m := D i ((C.t i).symm p)

/-- Local quotient operators describe one smooth Dolbeault operator when
their coefficients are smooth and their planes transform by the actual
complexified Jacobians. No bracket condition enters this definition. -/
structure IsOperator (C : Frames n m f) (D : X → X → QOp n m) : Prop where
  regular : ∀ i x, x ∈ (C.t i).source → CoeffSmooth (chartOp C D i) (C.t i x)
  overlap : ∀ i j x, x ∈ (C.t i).source → x ∈ (C.t j).source →
    ∀ z : Tang n m, z ∈ plane (D i x) → push (coordJac C.t i j x) z ∈ plane (D j x)

variable (C : Frames n m f)

lemma change_at (i j x : X) (hi : x ∈ (C.t i).source) :
    coordChange C.t i j (C.t i x) = C.t j x := by
  unfold coordChange
  rw [(C.t i).left_inv hi]

lemma chartOp_at (D : X → X → QOp n m) (i x : X) (hi : x ∈ (C.t i).source) :
    chartOp C D i (C.t i x) = D i x := by
  unfold chartOp
  rw [(C.t i).left_inv hi]

lemma chart_eventually (i j x : X) (hi : x ∈ (C.t i).source)
    (hj : x ∈ (C.t j).source) {P : TVec n m → Prop}
    (h : ∀ y, y ∈ (C.t i).source → y ∈ (C.t j).source → P (C.t i y)) :
    ∀ᶠ p in 𝓝 (C.t i x), P p := by
  have ht : Tendsto (C.t i).symm (𝓝 (C.t i x)) (𝓝 x) := by
    simpa only [(C.t i).left_inv hi] using
      ((C.t i).symm.continuousAt ((C.t i).map_source hi)).tendsto
  have h₁ : ∀ᶠ p in 𝓝 (C.t i x), p ∈ (C.t i).target :=
    (C.t i).open_target.mem_nhds ((C.t i).map_source hi)
  have h₂ : ∀ᶠ y in 𝓝 x, y ∈ (C.t j).source := (C.t j).open_source.mem_nhds hj
  refine (h₁.and (ht.eventually h₂)).mono ?_
  intro p hp
  have e := h ((C.t i).symm p) ((C.t i).map_target hp.1) hp.2
  rwa [(C.t i).right_inv hp.1] at e

/-- In these coordinates the real differential of f is the first
projection. Its complexification is projection (pr n m), used in barProj. -/
lemma df_in_chart (i x : X) (hi : x ∈ (C.t i).source) :
    fderiv ℝ (fun p => chartAt (BVec n) (f i) (f ((C.t i).symm p))) (C.t i x) =
      ContinuousLinearMap.fst ℝ (BVec n) (BVec m) := by
  have he : (fun p => chartAt (BVec n) (f i) (f ((C.t i).symm p))) =ᶠ[𝓝 (C.t i x)]
      (fun p : TVec n m => p.1) := by
    apply chart_eventually C i i x hi hi
    intro y hy _
    change chartAt (BVec n) (f i) (f ((C.t i).symm (C.t i y))) = (C.t i y).1
    rw [(C.t i).left_inv hy]
    exact (C.projects i y hy).2.symm
  rw [he.fderiv_eq]
  exact (ContinuousLinearMap.fst ℝ (BVec n) (BVec m)).hasFDerivAt.fderiv

lemma push_same (i x : X) (hi : x ∈ (C.t i).source) (z : Tang n m) :
    push (coordJac C.t i i x) z = z := by
  have he : coordChange C.t i i =ᶠ[𝓝 (C.t i x)] (fun p => p) := by
    apply chart_eventually C i i x hi hi
    intro y hy _
    exact change_at C i i y hy
  have hK : coordJac C.t i i x = ContinuousLinearMap.id ℝ (TVec n m) := by
    unfold coordJac
    rw [he.fderiv_eq]
    exact (ContinuousLinearMap.id ℝ (TVec n m)).hasFDerivAt.fderiv
  rw [hK]
  apply tang_ext
  · rw [real_push] <;> rfl
  · rw [imag_push] <;> rfl

def changeField (i j : X) (Z : TVec n m → Tang n m) (v : TVec n m) : Tang n m :=
  push (fderiv ℝ (coordChange C.t i j) (coordChange C.t j i v))
    (Z (coordChange C.t j i v))

lemma changeField_at (i j x : X) (hj : x ∈ (C.t j).source)
    (Z : TVec n m → Tang n m) :
    changeField C i j Z (C.t j x) = push (coordJac C.t i j x) (Z (C.t i x)) := by
  unfold changeField
  rw [change_at C j i x hj] <;> rfl

lemma changeField_smooth (i j x : X) (hi : x ∈ (C.t i).source)
    (hj : x ∈ (C.t j).source) {Z : TVec n m → Tang n m}
    (hz : FieldSmooth Z (C.t i x)) : FieldSmooth (changeField C i j Z) (C.t j x) := by
  have h : FieldSmooth (fun p => push (fderiv ℝ (coordChange C.t i j) p) (Z p))
      (coordChange C.t j i (C.t j x)) := by
    rw [change_at C j i x hj]
    exact smooth_push (C.smooth i j x hi hj) hz
  exact h.comp (C.smooth j i x hj hi)

lemma changeField_link (i j x : X) (hi : x ∈ (C.t i).source)
    (hj : x ∈ (C.t j).source) (Z : TVec n m → Tang n m) :
    ∀ᶠ p in 𝓝 (C.t i x), changeField C i j Z (coordChange C.t i j p) =
      push (fderiv ℝ (coordChange C.t i j) p) (Z p) := by
  apply chart_eventually C i j x hi hj
  intro y hyi hyj
  rw [change_at C i j y hyi]
  exact changeField_at C i j y hyj Z

lemma changeField_member (i j x : X) (hi : x ∈ (C.t i).source)
    (hj : x ∈ (C.t j).source) (M : X → X → Submodule ℂ (Tang n m))
    (hM : ∀ y, y ∈ (C.t i).source → y ∈ (C.t j).source →
      ∀ z : Tang n m, z ∈ M i y → push (coordJac C.t i j y) z ∈ M j y)
    (Z : TVec n m → Tang n m)
    (hz : ∀ᶠ p in 𝓝 (C.t i x), Z p ∈ M i ((C.t i).symm p)) :
    ∀ᶠ v in 𝓝 (C.t j x), changeField C i j Z v ∈ M j ((C.t j).symm v) := by
  have ht : Tendsto (coordChange C.t j i) (𝓝 (C.t j x)) (𝓝 (C.t i x)) := by
    simpa only [change_at C j i x hj] using (C.smooth j i x hj hi).continuousAt.tendsto
  have hm : ∀ᶠ v in 𝓝 (C.t j x),
      Z (coordChange C.t j i v) ∈ M i ((C.t i).symm (coordChange C.t j i v)) →
      changeField C i j Z v ∈ M j ((C.t j).symm v) := by
    apply chart_eventually C j i x hj hi
    intro y hyj hyi
    rw [change_at C j i y hyj, changeField_at C i j y hyj,
      (C.t i).left_inv hyi, (C.t j).left_inv hyj]
    exact hM y hyi hyj _
  exact (hm.and (ht.eventually hz)).mono fun _ h => h.1 h.2

lemma changeField_bracket (i j x : X) (hi : x ∈ (C.t i).source)
    (hj : x ∈ (C.t j).source) {A Y : TVec n m → Tang n m}
    (ha : FieldSmooth A (C.t i x)) (hy : FieldSmooth Y (C.t i x)) :
    lieC (changeField C i j A) (changeField C i j Y) (C.t j x) =
      push (coordJac C.t i j x) (lieC A Y (C.t i x)) := by
  have ha' : FieldSmooth (changeField C i j A) (coordChange C.t i j (C.t i x)) := by
    rw [change_at C i j x hi]
    exact changeField_smooth C i j x hi hj ha
  have hy' : FieldSmooth (changeField C i j Y) (coordChange C.t i j (C.t i x)) := by
    rw [change_at C i j x hi]
    exact changeField_smooth C i j x hi hj hy
  have e := lieC_change (C.smooth i j x hi hj) ha hy ha' hy'
    (changeField_link C i j x hi hj A) (changeField_link C i j x hi hj Y)
  rw [change_at C i j x hi] at e
  exact e

/- Fibers are stored in the chart centered at their point. Directions in
any other chart are converted by the complexified derivative. push_base
proves that the second conversion is independent of its lift. -/

def moveVertical (i x : X) (hi : x ∈ (C.t i).source) (a : vertical n m) :
    vertical n m :=
  ⟨push (coordJac C.t i x x) a.1, push_vertical (C.fiber i x x hi (C.center x)) a.2⟩

def moveBase (D : X → X → QOp n m) (i x : X) (b : Base01 n) : Base01 n :=
  barProj (push (coordJac C.t i x x) (standardLift (chartOp C D i (C.t i x)) b))

abbrev TensorField (D : X → X → QOp n m) :=
  ∀ x : X, TensorProduct ℂ (vertical n m) (Base01 n) →ₗ[ℂ] NormalFiber (D x x)

/-- Smoothness in local frames. Fixed pure tensors span the tensor fiber.
A quotient-valued column is smooth when it has a smooth representative
in the local complex tangent frame. -/
def SmoothInFrames (D : X → X → QOp n m) (L : TensorField D) : Prop :=
  ∀ (i : X) (a : vertical n m) (b : Base01 n), ∃ W : TVec n m → Tang n m,
    ∀ (x : X) (hi : x ∈ (C.t i).source), FieldSmooth W (C.t i x) ∧
      L x (moveVertical C i x hi a ⊗ₜ[ℂ] moveBase C D i x b) =
        qD (D x x) (push (coordJac C.t i x x) (W (C.t i x)))

/-- The defining identity for all smooth local sections, expressed on
germs in every adapted chart. -/
def BracketRule (D : X → X → QOp n m) (L : TensorField D) : Prop :=
  ∀ (i x : X) (hi : x ∈ (C.t i).source) (A Y : TVec n m → Tang n m),
    FieldSmooth A (C.t i x) → FieldSmooth Y (C.t i x) →
    ∀ (hv : ∀ᶠ p in 𝓝 (C.t i x), A p ∈ vertical n m),
      (∀ᶠ p in 𝓝 (C.t i x), Y p ∈ plane (chartOp C D i p)) →
      L x (moveVertical C i x hi ⟨A (C.t i x), hv.self_of_nhds⟩ ⊗ₜ[ℂ]
        moveBase C D i x (barProj (Y (C.t i x)))) =
          qD (D x x) (push (coordJac C.t i x x) (lieC A Y (C.t i x)))

/-- Construct the linear map on the actual complex tensor product. -/
def constructed (D : X → X → QOp n m) (hd : IsOperator C D) : TensorField D :=
  fun x => ((qD (D x x)).comp frontIn).comp
    (TensorProduct.lift (columns (hd.regular x x (C.center x))))

/-- Compute in an arbitrary chart by transporting both germs to the
center chart. This is the gluing step for the local normal tensors. -/
lemma constructed_rule (D : X → X → QOp n m) (hd : IsOperator C D) :
    BracketRule C D (constructed C D hd) := by
  intro i x hi A Y ha hy hv he
  have h₀ := C.center x
  have ha' := changeField_smooth C i x x hi h₀ ha
  have hy' := changeField_smooth C i x x hi h₀ hy
  have hv' := changeField_member C i x x hi h₀ (fun _ _ => vertical n m)
    (fun y hiy hxy _ hz => push_vertical (C.fiber i x y hiy hxy) hz) A hv
  have he' := changeField_member C i x x hi h₀ (fun j y => plane (D j y))
    (fun y hiy hxy => hd.overlap i x y hiy hxy) Y he
  have ea : moveVertical C i x hi ⟨A (C.t i x), hv.self_of_nhds⟩ =
      (⟨changeField C i x A (C.t x x), hv'.self_of_nhds⟩ : vertical n m) := by
    apply Subtype.ext
    exact (changeField_at C i x x h₀ A).symm
  have eb : moveBase C D i x (barProj (Y (C.t i x))) =
      barProj (changeField C i x Y (C.t x x)) := by
    rw [changeField_at C i x x h₀ Y]
    exact push_base (C.fiber i x x hi h₀) he.self_of_nhds
  rw [ea, eb, ← changeField_bracket C i x x hi h₀ ha hy]
  exact local_formula (hd.regular x x h₀) (D x x) (chartOp_at C D x x h₀)
    ha' hy' hv' he'

lemma rule_on_frames (D : X → X → QOp n m) (hd : IsOperator C D)
    {L : TensorField D} (h : BracketRule C D L) (i x : X)
    (hi : x ∈ (C.t i).source) (a : vertical n m) (b : Base01 n) :
    L x (moveVertical C i x hi a ⊗ₜ[ℂ] moveBase C D i x b) =
      qD (D x x) (push (coordJac C.t i x x)
        (lieC (fun _ => a.1) (fun p => standardLift (chartOp C D i p) b) (C.t i x))) := by
  have e := h i x hi (fun _ => a.1) (fun p => standardLift (chartOp C D i p) b)
    (smooth_fixed a.1) (smooth_standard (hd.regular i x hi) b)
    (Eventually.of_forall fun _ => a.2)
    (Eventually.of_forall fun p => standard_plane (chartOp C D i p) b)
  rw [standard_base] at e
  exact e

lemma smooth_of_rule (D : X → X → QOp n m) (hd : IsOperator C D)
    {L : TensorField D} (h : BracketRule C D L) : SmoothInFrames C D L := by
  intro i a b
  refine ⟨lieC (fun _ => a.1) (fun p => standardLift (chartOp C D i p) b), ?_⟩
  intro x hi
  exact ⟨smooth_bracket (smooth_fixed a.1) (smooth_standard (hd.regular i x hi) b),
    rule_on_frames C D hd h i x hi a b⟩

/-- Tensoriality and lift independence of the normal mixed bracket.
The right inverse standardLift supplies every base vector in the uniqueness
argument. The conclusion does not impose the lifting condition of Lemma 2.9. -/
theorem normalMixedBracket (D : X → X → QOp n m) (hd : IsOperator C D) :
    ∃! L : TensorField D, SmoothInFrames C D L ∧ BracketRule C D L := by
  have h := constructed_rule C D hd
  refine ⟨constructed C D hd, ⟨smooth_of_rule C D hd h, h⟩, ?_⟩
  intro L hL
  funext x
  apply LinearMap.ext
  intro t
  refine TensorProduct.inductionOn (motive := fun z => L x z = constructed C D hd x z) t ?_ ?_
  · intro a b
    have hx := C.center x
    have e := (rule_on_frames C D hd hL.2 x x hx a b).trans
      (rule_on_frames C D hd h x x hx a b).symm
    have ea : moveVertical C x x hx a = a := by
      apply Subtype.ext
      exact push_same C x x hx a.1
    have eb : moveBase C D x x b = b := by
      unfold moveBase
      rw [push_same C x x hx, standard_base]
    rw [ea, eb] at e
    exact e
  · intro s u hs hu
    rw [map_add, map_add, hs, hu]

end Geometry

end NzLean.ComplexGeometry.MixedBracketTensor

end
