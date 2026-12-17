import ComplexFiberBundle.Geometry.DolbeaultOperators.LiftingInFiberCoordinates

/-!
Li–Sheng, Lemmas 2.9 and 2.12, lem:LC_coordinates and lem:LC_space.
This is the coordinate criterion needed for the affine-space argument.
The graph and the vertical distribution are those of Lemma 2.9. We
express their bracket test using complex differentiability on actual
fiber slices. The translation and direct-image identification are left
to the parent module.
-/

noncomputable section

open TopologicalSpace Filter Set
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry.LocalDolbeault (dbar dbar_verticalSlice)
open NonlinearHodge.PaperGeometry.ComplexConnections (toConj ofConj)
open NzLean.ComplexGeometry.AdaptedLifts
open NzLean.ComplexGeometry.AdaptedLifts.Atlas
open NzLean.ComplexGeometry.CoordinateLifting29

namespace ComplexFiberBundle.Geometry.DolbeaultOperators.Liftable

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u v

variable {n m : ℕ}

lemma antiPart_I (R : RealFrame n m) (b : BVec n) :
    antiPart R (Complex.I • b) = -(Complex.I • antiPart R b) := by
  change (2 : ℝ)⁻¹ • (R (Complex.I • b) +
      Complex.I • R (Complex.I • Complex.I • b)) =
    -(Complex.I • ((2 : ℝ)⁻¹ • (R b + Complex.I • R (Complex.I • b))))
  rw [← smul_comm ((2 : ℝ)⁻¹) Complex.I, ← smul_neg, smul_add Complex.I,
    smul_smul Complex.I Complex.I, Complex.I_mul_I, neg_one_smul, map_neg,
    smul_neg Complex.I, smul_smul Complex.I Complex.I, Complex.I_mul_I,
    neg_one_smul]
  apply congrArg (fun z : TVec n m => (2 : ℝ)⁻¹ • z)
  abel

private def columnR (R : RealFrame n m) : BVec n →ₗ[ℝ] BVec m where
  toFun b := (antiPart R b).2
  map_add' a b := by
    have h : antiPart R (a + b) = antiPart R a + antiPart R b := by
      unfold antiPart
      simp only [smul_add, map_add]
      abel
    exact congrArg Prod.snd h
  map_smul' r b := by
    have h : antiPart R (r • b) = r • antiPart R b := by
      unfold antiPart
      rw [map_smul, ← smul_comm r Complex.I, map_smul,
        ← smul_comm r Complex.I, ← smul_add, smul_comm ((2 : ℝ)⁻¹) r]
    exact congrArg Prod.snd h

private def columnL (R : RealFrame n m) : BVec n →L[ℝ] BVec m :=
  (columnR R).toContinuousLinearMap

section Calculus

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [SMulCommClass ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [SMulCommClass ℝ ℂ F]

private lemma realScalar (r : ℝ) (y : F) : (r : ℂ) • y = r • y :=
  IsScalarTower.algebraMap_smul ℂ r y

private lemma barReal (g : E → F) (p w : E) :
    dbar g p w = (2 : ℝ)⁻¹ •
      (fderiv ℝ g p w + Complex.I • fderiv ℝ g p (Complex.I • w)) := by
  have hc : (↑((2 : ℝ)⁻¹) : ℂ) = (2 : ℂ)⁻¹ := by norm_num
  rw [← realScalar ((2 : ℝ)⁻¹), hc]
  unfold dbar
  first
  | rfl
  | simp only [one_div] <;> rfl
  | simp only [← realScalar, one_div] <;> norm_num <;> rfl
  | norm_num [one_div, div_eq_mul_inv, smul_add, smul_smul, mul_comm] <;> rfl

private lemma barZero (g : E → F) (p : E) : dbar g p 0 = 0 := by
  simp only [barReal, smul_zero, map_zero, add_zero]

private lemma barGerm {g k : E → F} {p : E}
    (he : g =ᶠ[𝓝 p] k) (hk : DifferentiableAt ℝ k p) (w : E) :
    dbar g p w = dbar k p w := by
  rw [barReal, barReal, (hk.hasFDerivAt.congr_of_eventuallyEq he).fderiv]

private def directional (a b : E) (g : E → F) (p : E) : F :=
  fderiv ℝ g p a - dbar g p a + dbar g p b

private lemma directional_zero {g : E → F} {p : E} (a b : E)
    (he : g =ᶠ[𝓝 p] fun _ => (0 : F)) : directional a b g p = 0 := by
  have hc : HasFDerivAt (fun _ : E => (0 : F)) (0 : E →L[ℝ] F) p :=
    hasFDerivAt_const _ _
  unfold directional
  simp only [barReal, (hc.congr_of_eventuallyEq he).fderiv,
    ContinuousLinearMap.zero_apply, smul_zero, add_zero, sub_zero]

end Calculus

/-- The smooth Cauchy–Riemann condition is complex differentiability. -/
private lemma complex_iff {k : BVec m → BVec m} {p : BVec m}
    (hk : DifferentiableAt ℝ k p) :
    DifferentiableAt ℂ k p ↔ ∀ w, dbar k p w = 0 := by
  constructor
  · intro h w
    have hr : HasFDerivAt k ((fderiv ℂ k p).restrictScalars ℝ) p :=
      h.hasFDerivAt.restrictScalars ℝ
    rw [barReal, hr.fderiv]
    change (2 : ℝ)⁻¹ • (fderiv ℂ k p w +
      Complex.I • fderiv ℂ k p (Complex.I • w)) = 0
    rw [map_smul, smul_smul, Complex.I_mul_I, neg_one_smul,
      add_neg_cancel, smul_zero]
  · intro h
    let L := fderiv ℝ k p
    have hI (w : BVec m) : L (Complex.I • w) = Complex.I • L w := by
      have hs : L w + Complex.I • L (Complex.I • w) = 0 := by
        have e := h w
        rw [barReal] at e
        exact (smul_eq_zero.mp e).resolve_left (by norm_num)
      have e : Complex.I • (L w + Complex.I • L (Complex.I • w)) =
          Complex.I • (0 : BVec m) :=
        congrArg (fun y : BVec m => Complex.I • y) hs
      rw [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul,
        smul_zero, ← sub_eq_add_neg] at e
      exact (sub_eq_zero.mp e).symm
    let C : BVec m →L[ℂ] BVec m :=
      { toFun := fun y => L y
        map_add' := fun a b => map_add L a b
        map_smul' := by
          intro c y
          change L (c • y) = c • L y
          rw [← Complex.re_add_im c]
          simp only [add_smul, mul_smul, realScalar, map_add, map_smul, hI]
        cont := L.continuous }
    have hreal : HasFDerivAt k L p := hk.hasFDerivAt
    have hc : HasFDerivAt k C p := by
      first
      | exact hreal
      | rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hreal ⊢
        exact hreal
    exact hc.differentiableAt

private lemma slice_iff (g : TVec n m → BVec m) (p : TVec n m)
    (hg : DifferentiableAt ℝ g p) :
    DifferentiableAt ℂ (fun z : BVec m => g (p.1,z)) p.2 ↔
      ∀ w : BVec m, dbar g p (0,w) = 0 := by
  have hs : ContDiffAt ℝ ∞ (fun z : BVec m => (p.1,z)) p.2 :=
    contDiffAt_const.prodMk contDiffAt_id
  have hk : DifferentiableAt ℝ (fun z : BVec m => g (p.1,z)) p.2 :=
    hg.comp p.2 (hs.differentiableAt (by simp))
  rw [complex_iff hk]
  have he (w : BVec m) :
      dbar (fun z => g (p.1,z)) p.2 w = dbar g p (0,w) :=
    dbar_verticalSlice (f := g) (b := p.1) (z := p.2) hg w
  exact ⟨fun h w => (he w).symm.trans (h w),
    fun h w => (he w).trans (h w)⟩

private lemma complementary (a b : BVec n) :
    a - (2 : ℝ)⁻¹ • (a + Complex.I • b) =
      (2 : ℝ)⁻¹ • (a - Complex.I • b) := by
  apply sub_eq_iff_eq_add.mpr
  rw [← smul_add,
    show a - Complex.I • b + (a + Complex.I • b) = a + a by abel,
    ← two_smul ℝ, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
    one_smul]

/-- Differentiating a varying antiholomorphic base argument contributes
its holomorphic derivative to the antiholomorphic derivative of the column. -/
private lemma varying_column (g : TVec n m → BVec n →L[ℝ] BVec m)
    (p : TVec n m) (v : TVec n m → BVec n)
    (hg : DifferentiableAt ℝ (fun t : TVec n m × BVec n => g t.1 t.2) (p,v p))
    (hv : DifferentiableAt ℝ v p)
    (hI : ∀ b, g p (Complex.I • b) = -(Complex.I • g p b)) :
    DifferentiableAt ℝ (fun t => g t (v t)) p ∧
      ∀ w, dbar (fun t => g t (v t)) p w =
        dbar (fun t => g t (v p)) p w + g p (fderiv ℝ v p w - dbar v p w) := by
  let F : TVec n m × BVec n → BVec m := fun t => g t.1 t.2
  let L := fderiv ℝ F (p,v p)
  let D := fderiv ℝ v p
  have hL : HasFDerivAt F L (p,v p) := hg.hasFDerivAt
  have it : HasFDerivAt (fun t : TVec n m => t)
      (ContinuousLinearMap.id ℝ (TVec n m)) p :=
    (ContinuousLinearMap.id ℝ (TVec n m)).hasFDerivAt
  have ib : HasFDerivAt (fun b : BVec n => b)
      (ContinuousLinearMap.id ℝ (BVec n)) (v p) :=
    (ContinuousLinearMap.id ℝ (BVec n)).hasFDerivAt
  have cv : HasFDerivAt (fun _ : TVec n m => v p)
      (0 : TVec n m →L[ℝ] BVec n) p := hasFDerivAt_const _ _
  have cp : HasFDerivAt (fun _ : BVec n => p)
      (0 : BVec n →L[ℝ] TVec n m) (v p) := hasFDerivAt_const _ _
  have run := hL.comp p (it.prodMk hv.hasFDerivAt)
  have fixed := hL.comp p (it.prodMk cv)
  have arg := hL.comp (v p) (cp.prodMk ib)
  have lin : HasFDerivAt (fun b => g p b) (g p) (v p) := (g p).hasFDerivAt
  have ev (b : BVec n) : L (0,b) = g p b :=
    DFunLike.congr_fun (arg.unique lin) b
  have hd (w : TVec n m) :
      fderiv ℝ (fun t => g t (v t)) p w =
        fderiv ℝ (fun t => g t (v p)) p w + g p (D w) := by
    have er : fderiv ℝ (fun t => g t (v t)) p w = L (w,D w) :=
      DFunLike.congr_fun run.fderiv w
    have ef : fderiv ℝ (fun t => g t (v p)) p w = L (w,0) :=
      DFunLike.congr_fun fixed.fderiv w
    have e : (w,D w) = (w,(0 : BVec n)) + ((0 : TVec n m),D w) :=
      Prod.ext (add_zero w).symm (zero_add (D w)).symm
    rw [er, ef, e, map_add, ev]
  refine ⟨run.differentiableAt, ?_⟩
  intro w
  rw [barReal, barReal, barReal, hd w, hd (Complex.I • w),
    smul_add Complex.I, add_add_add_comm, smul_add ((2 : ℝ)⁻¹),
    complementary, map_smul (g p), map_sub (g p), hI, sub_neg_eq_add]

private def barredBase (z : CT n m) : BVec n := (ofConj z.2).1

/-- The bracket of a vertical antiholomorphic germ with a graph germ
lies in the graph precisely when the vertical column derivative vanishes. -/
private lemma graph_test (g : TVec n m → BVec n →L[ℝ] BVec m)
    (p : TVec n m)
    (hg : ∀ b, DifferentiableAt ℝ (fun t : TVec n m × BVec n => g t.1 t.2) (p,b))
    (hI : ∀ b, g p (Complex.I • b) = -(Complex.I • g p b))
    (A Y : TVec n m → CT n m) (rY : FieldRegular Y p)
    (ha : ∀ᶠ t in 𝓝 p, A t ∈ Vbar n m)
    (hy : ∀ᶠ t in 𝓝 p, (Y t).1 = (0,g t (barredBase (Y t)))) :
    (bracket A Y p).1 = (0,g p (barredBase (bracket A Y p))) ↔
      dbar (fun t => g t (barredBase (Y p))) p (ofConj (A p).2) = 0 := by
  let v (t : TVec n m) := barredBase (Y t)
  let w := ofConj (A p).2
  have hA := ((vertical_iff (A p)).mp ha.self_of_nhds).1
  have hv : DifferentiableAt ℝ v p := rY.2.2.1.differentiableAt (by simp)
  have chain := varying_column g p v (hg (v p)) hv hI
  have a₀ : (fun t => (A t).1.1) =ᶠ[𝓝 p] fun _ => (0 : BVec n) :=
    ha.mono fun t ht => congrArg Prod.fst ((vertical_iff _).mp ht).1
  have a₁ : (fun t => (A t).1.2) =ᶠ[𝓝 p] fun _ => (0 : BVec m) :=
    ha.mono fun t ht => congrArg Prod.snd ((vertical_iff _).mp ht).1
  have a₂ : (fun t => barredBase (A t)) =ᶠ[𝓝 p] fun _ => (0 : BVec n) :=
    ha.mono fun t ht => ((vertical_iff _).mp ht).2
  have y₀ : (fun t => (Y t).1.1) =ᶠ[𝓝 p] fun _ => (0 : BVec n) :=
    hy.mono fun t ht => congrArg Prod.fst ht
  have y₁ : (fun t => (Y t).1.2) =ᶠ[𝓝 p] fun t => g t (v t) :=
    hy.mono fun t ht => congrArg Prod.snd ht
  have e₀ : (bracket A Y p).1.1 = 0 := by
    change directional (A p).1 w (fun t => (Y t).1.1) p -
      directional (Y p).1 (ofConj (Y p).2) (fun t => (A t).1.1) p = _
    rw [directional_zero _ _ y₀, directional_zero _ _ a₀, sub_zero]
  have e₁ : (bracket A Y p).1.2 = dbar (fun t => g t (v t)) p w := by
    change directional (A p).1 w (fun t => (Y t).1.2) p -
      directional (Y p).1 (ofConj (Y p).2) (fun t => (A t).1.2) p = _
    rw [directional_zero _ _ a₁, sub_zero, hA]
    unfold directional
    rw [map_zero, barZero, sub_zero, zero_add, barGerm y₁ chain.1 w]
  have e₂ : barredBase (bracket A Y p) = fderiv ℝ v p w - dbar v p w := by
    change directional w (A p).1 v p -
      directional (ofConj (Y p).2) (Y p).1 (fun t => barredBase (A t)) p = _
    rw [directional_zero _ _ a₂, sub_zero, hA]
    unfold directional
    rw [barZero, add_zero]
  have e : (bracket A Y p).1.2 =
      dbar (fun t => g t (v p)) p w + g p (barredBase (bracket A Y p)) := by
    rw [e₁, chain.2 w, e₂]
  change (bracket A Y p).1 = (0,g p (barredBase (bracket A Y p))) ↔
    dbar (fun t => g t (v p)) p w = 0
  constructor
  · intro h
    have he : (bracket A Y p).1.2 = g p (barredBase (bracket A Y p)) :=
      congrArg Prod.snd h
    rw [e] at he
    exact add_right_cancel (he.trans (zero_add _).symm)
  · intro h
    apply Prod.ext
    · exact e₀
    · change (bracket A Y p).1.2 = g p (barredBase (bracket A Y p))
      rw [e, h, zero_add]

abbrev Columns (n m : ℕ) (X : Type u) := X → X → BVec n → BVec m

variable {X : Type u} {S : Type v} [TopologicalSpace X] [TopologicalSpace S]
  [ChartedSpace (TVec n m) X] [ChartedSpace (BVec n) S]
  [IsManifold 𝓘(ℝ,TVec n m) ∞ X] [IsManifold 𝓘(ℂ,BVec n) ∞ S]
  {f : X → S} (G : Atlas n m f)

def SmoothInCharts (C : Columns n m X) : Prop :=
  ∀ i x, x ∈ (G.t i).source → ∀ b : BVec n,
    ContDiffAt ℝ ∞ (fun t : TVec n m × BVec n =>
      C i ((G.t i).symm t.1) t.2) (G.t i x,b)

def HolomorphicColumns (C : Columns n m X) : Prop :=
  ∀ i x, x ∈ (G.t i).source → ∀ b : BVec n,
    DifferentiableAt ℂ (fun z : BVec m =>
      C i ((G.t i).symm ((G.t i x).1,z)) b) (G.t i x).2

def RegularColumns (C : Columns n m X) : Prop :=
  SmoothInCharts G C ∧ HolomorphicColumns G C

private lemma chartCriterion (d : X → QOp n m) (hd : G.SmoothD d)
    (H : X → Lift n m) (hH : G.Inducing d H)
    (i x : X) (hi : x ∈ (G.t i).source) :
    BracketAt G d i x ↔ ∀ b : BVec n,
      DifferentiableAt ℂ (fun z : BVec m =>
        G.coeff d i ((G.t i).symm ((G.t i x).1,z)) b) (G.t i x).2 := by
  let p := G.t i x
  let R (t : TVec n m) := G.framed i ((G.t i).symm t)
    (standardLift (d ((G.t i).symm t)))
  let g (t : TVec n m) := columnL (R t)
  have hs (b : BVec n) : ContDiffAt ℝ ∞
      (fun t : TVec n m × BVec n => g t.1 t.2) (p,b) := hd i x hi b
  have col (b : BVec n) : ContDiffAt ℝ ∞ (fun t => g t b) p := by
    have ht : ContDiffAt ℝ ∞ (fun t : TVec n m => (t,b)) p :=
      contDiffAt_id.prodMk contDiffAt_const
    exact (hs b).comp p ht
  have hI (b : BVec n) : g p (Complex.I • b) = -(Complex.I • g p b) :=
    congrArg Prod.snd (antiPart_I (R p) b)
  have ev : ∀ᶠ t in 𝓝 p, (G.t i).symm t ∈ (G.t i).source := by
    filter_upwards [(G.t i).open_target.mem_nhds ((G.t i).map_source hi)] with t ht
    exact (G.t i).map_target ht
  have out (z : CT n m) : InChart G i x (Ebar (d x)) z ↔
      z.1 = (0,g p (barredBase z)) := by
    change InChart G i x (Ebar (d x)) z ↔
      z.1 = (0,G.coeff d i ((G.t i).symm (G.t i x)) (barredBase z))
    rw [(G.t i).left_inv hi]
    exact planeInChart G d hd H hH i x hi z
  have test (A Y : TVec n m → CT n m) (rY : FieldRegular Y p)
      (ha : ∀ᶠ t in 𝓝 p, A t ∈ Vbar n m)
      (hy : ∀ᶠ t in 𝓝 p, (Y t).1 = (0,g t (barredBase (Y t)))) :
      InChart G i x (Ebar (d x)) (bracket A Y p) ↔
        dbar (fun t => g t (barredBase (Y p))) p (ofConj (A p).2) = 0 :=
    (out _).trans (graph_test g p (fun b => (hs b).differentiableAt (by simp))
      hI A Y rY ha hy)
  have hc (b : BVec n) :
      DifferentiableAt ℂ (fun z : BVec m => g (p.1,z) b) p.2 ↔
        ∀ w : BVec m, dbar (fun t => g t b) p (0,w) = 0 :=
    slice_iff (fun t => g t b) p ((col b).differentiableAt (by simp))
  change BracketAt G d i x ↔ ∀ b : BVec n,
    DifferentiableAt ℂ (fun z : BVec m => g (p.1,z) b) p.2
  constructor
  · intro h b
    apply (hc b).mpr
    intro w
    let A : TVec n m → CT n m := fun _ => (0,toConj ((0 : BVec n),w))
    let Y : TVec n m → CT n m := fun t => ((0,g t b),toConj (b,(0 : BVec m)))
    have rA : FieldRegular A p :=
      ⟨contDiffAt_const,contDiffAt_const,contDiffAt_const,contDiffAt_const⟩
    have rY : FieldRegular Y p :=
      ⟨contDiffAt_const,col b,contDiffAt_const,contDiffAt_const⟩
    have ha : ∀ᶠ t in 𝓝 p, A t ∈ Vbar n m :=
      Filter.Eventually.of_forall fun t => (vertical_iff (A t)).mpr ⟨rfl,rfl⟩
    have hy : ∀ᶠ t in 𝓝 p, (Y t).1 = (0,g t (barredBase (Y t))) :=
      Filter.Eventually.of_forall fun _ => rfl
    have ia : ∀ᶠ t in 𝓝 p,
        InChart G i ((G.t i).symm t) (Vbar n m) (A t) :=
      (ev.and ha).mono fun t ht => (verticalInChart G i _ ht.1 (A t)).mpr ht.2
    have iy : ∀ᶠ t in 𝓝 p,
        InChart G i ((G.t i).symm t) (Ebar (d ((G.t i).symm t))) (Y t) :=
      (ev.and hy).mono fun t ht =>
        (planeInChart G d hd H hH i _ ht.1 (Y t)).mpr ht.2
    exact (test A Y rY ha hy).mp (h A Y rA rY ia iy)
  · intro h A Y _ rY ia iy
    have ha : ∀ᶠ t in 𝓝 p, A t ∈ Vbar n m :=
      (ev.and ia).mono fun t ht => (verticalInChart G i _ ht.1 (A t)).mp ht.2
    have hy : ∀ᶠ t in 𝓝 p, (Y t).1 = (0,g t (barredBase (Y t))) :=
      (ev.and iy).mono fun t ht =>
        (planeInChart G d hd H hH i _ ht.1 (Y t)).mp ht.2
    have hw : ofConj (A p).2 = ((0 : BVec n),(ofConj (A p).2).2) :=
      Prod.ext ((vertical_iff _).mp ha.self_of_nhds).2 rfl
    apply (test A Y rY ha hy).mpr
    rw [hw]
    exact (hc (barredBase (Y p))).mp (h (barredBase (Y p))) _

/-- Smooth quotient operators satisfy the lifting condition exactly when
all their unbarred vertical columns are holomorphic along fiber slices. -/
theorem smoothLifting_iff [T2Space X] [SecondCountableTopology X]
    (d : X → QOp n m) :
    (G.SmoothD d ∧ Lifting G d) ↔ RegularColumns G (G.coeff d) := by
  constructor
  · intro h
    obtain ⟨H,hH,_⟩ := (lemma29 G d h.1).2.1.mp h.2
    exact ⟨h.1,fun i x hi =>
      (chartCriterion G d h.1 H hH i x hi).mp (h.2 i x hi)⟩
  · intro h
    let _ : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (TVec n m) X
    obtain ⟨H,hH⟩ :=
      (NzLean.ComplexGeometry.smoothGluingOfInducingLifts.{u,v,0} f G d h.1).2.2
        (inferInstance : T2Space X) (inferInstance : SigmaCompactSpace X)
    exact ⟨h.1,fun i x hi =>
      (chartCriterion G d h.1 H hH i x hi).mpr (h.2 i x hi)⟩

end ComplexFiberBundle.Geometry.DolbeaultOperators.Liftable

end