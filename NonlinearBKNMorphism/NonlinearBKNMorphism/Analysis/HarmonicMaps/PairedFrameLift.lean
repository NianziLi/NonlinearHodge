import NonlinearBKNMorphism.Analysis.HarmonicMaps.ConvergentFrameJets
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Lift a pair of elliptic operators to the space of positions and increments.
The two projections have exactly the prescribed trace operators. The rotation
of the columns gives ellipticity in the increment directions as well. -/

set_option maxHeartbeats 2700000

noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace ComplexFiberBundle.Analysis.HarmonicMaps.EllipticLimit
open LocalCompactness

abbrev TangentModel (E : Type*) := WithLp 2 (E × E)

section Splitting
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def splitModel : TangentModel E ≃L[ℝ] E × E :=
  (WithLp.linearEquiv 2 ℝ (E × E)).toContinuousLinearEquiv

def foot : TangentModel E →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ E E).comp (splitModel E).toContinuousLinearMap

def vertical : TangentModel E →L[ℝ] E :=
  (ContinuousLinearMap.snd ℝ E E).comp (splitModel E).toContinuousLinearMap

def joinPoint : E × E →L[ℝ] TangentModel E := (splitModel E).symm.toContinuousLinearMap

def horizontal : E →L[ℝ] TangentModel E := (joinPoint E).comp (ContinuousLinearMap.inl ℝ E E)

def displaced (t : ℝ) : TangentModel E →L[ℝ] E := foot E + t • vertical E

@[simp] theorem foot_join (p : E × E) : foot E (joinPoint E p) = p.1 :=
  congrArg Prod.fst ((splitModel E).apply_symm_apply p)

@[simp] theorem vertical_join (p : E × E) : vertical E (joinPoint E p) = p.2 :=
  congrArg Prod.snd ((splitModel E).apply_symm_apply p)

@[simp] theorem foot_horizontal (v : E) : foot E (horizontal E v) = v := by
  rw [horizontal,ContinuousLinearMap.comp_apply,foot_join] <;> rfl

@[simp] theorem vertical_horizontal (v : E) : vertical E (horizontal E v) = 0 := by
  rw [horizontal,ContinuousLinearMap.comp_apply,vertical_join] <;> rfl

theorem displaced_apply (t : ℝ) (p : TangentModel E) :
    displaced E t p = foot E p + t • vertical E p := rfl

theorem displaced_lim : Tendsto (fun n => displaced E (spacing n)) atTop (𝓝 (foot E)) := by
  have h := (tendsto_const_nhds (x := foot E)).add
    (spacing_lim.smul (tendsto_const_nhds (x := vertical E)))
  simpa only [displaced,zero_smul,add_zero] using h

end Splitting

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {ι : Type*} [Fintype ι]

theorem displacedPath {s : ℕ → ℕ} {z : ℕ → TangentModel E} {x : TangentModel E}
    (hs : Tendsto s atTop atTop) (hz : Tendsto z atTop (𝓝 x)) :
    Tendsto (fun k => displaced E (spacing (s k)) (z k)) atTop (𝓝 (foot E x)) :=
  applyLim ((displaced_lim E).comp hs) hz

theorem displacedRate {s : ℕ → ℕ} {z : ℕ → TangentModel E} {x : TangentModel E}
    (hz : Tendsto z atTop (𝓝 x)) :
    Tendsto (fun k => (spacing (s k))⁻¹ • (displaced E (spacing (s k)) (z k) - foot E (z k)))
      atTop (𝓝 (vertical E x)) := by
  refine (((vertical E).continuous.tendsto _).comp hz).congr' (Eventually.of_forall fun k => ?_)
  change vertical E (z k) = (spacing (s k))⁻¹ •
    (displaced E (spacing (s k)) (z k) - foot E (z k))
  rw [displaced_apply,add_sub_cancel_left,inv_smul_smul₀ (spacing_pos (s k)).ne']

theorem secantLimit {f : E → F} {s : ℕ → ℕ} {z : ℕ → TangentModel E} {x : TangentModel E}
    (hd : ∀ᶠ y in 𝓝 (foot E x), DifferentiableAt ℝ f y)
    (hc : ContinuousAt (fderiv ℝ f) (foot E x)) (hs : Tendsto s atTop atTop)
    (hz : Tendsto z atTop (𝓝 x)) :
    Tendsto (fun k => (spacing (s k))⁻¹ •
      (f (displaced E (spacing (s k)) (z k)) - f (foot E (z k)))) atTop
      (𝓝 (fderiv ℝ f (foot E x) (vertical E x))) :=
  scaleChain hd hc (((foot E).continuous.tendsto _).comp hz)
    (displacedPath hs hz) (displacedRate (s := s) hz)

private theorem chordDerivative {t : ℝ} (ht : t ≠ 0) {f g : E → F} {x : TangentModel E}
    (hf : DifferentiableAt ℝ f (foot E x)) (hg : DifferentiableAt ℝ g (displaced E t x)) :
    HasFDerivAt (fun y => t⁻¹ • (g (displaced E t y) - f (foot E y)))
      (((t⁻¹ • (fderiv ℝ g (displaced E t x) - fderiv ℝ f (foot E x))).comp (foot E)) +
       (fderiv ℝ g (displaced E t x)).comp (vertical E)) x := by
  have he : ((t⁻¹ • (fderiv ℝ g (displaced E t x) - fderiv ℝ f (foot E x))).comp (foot E)) +
       (fderiv ℝ g (displaced E t x)).comp (vertical E) =
       t⁻¹ • ((fderiv ℝ g (displaced E t x)).comp (displaced E t) -
         (fderiv ℝ f (foot E x)).comp (foot E)) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,displaced_apply,map_add,
      map_smul,smul_sub,smul_add,inv_smul_smul₀ ht]
    abel
  rw [he]
  exact ((hg.hasFDerivAt.comp x (displaced E t).hasFDerivAt).sub
    (hf.hasFDerivAt.comp x (foot E).hasFDerivAt)).const_smul t⁻¹

def rotation (t : ℝ) : ℝ := 2 / (1 + t ^ 2)

theorem rotation_pos (t : ℝ) : 0 < rotation t := by unfold rotation; positivity

theorem rotation_lim : Tendsto (fun n => rotation (spacing n)) atTop (𝓝 2) := by
  have h := (tendsto_const_nhds (x := (2 : ℝ))).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add (spacing_lim.pow 2)) (by norm_num)
  simp only [zero_pow (by decide : 2 ≠ 0),add_zero,div_one] at h
  exact h.congr' (Eventually.of_forall fun n => rfl)

def mixed (A B : ℕ → E → ι → E) (n : ℕ) (z : TangentModel E) : ι ⊕ ι → TangentModel E
  | .inl i => joinPoint E (A n (foot E z) i,
      (spacing n)⁻¹ • (B n (displaced E (spacing n) z) i - A n (foot E z) i) -
      (spacing n * rotation (spacing n)) • B n (displaced E (spacing n) z) i)
  | .inr i => joinPoint E (0,rotation (spacing n) • B n (displaced E (spacing n) z) i)

def liftedFrame (V : E → ι → E) (z : TangentModel E) : ι ⊕ ι → TangentModel E
  | .inl i => joinPoint E (V (foot E z) i,
      fderiv ℝ (fun y => V y i) (foot E z) (vertical E z))
  | .inr i => joinPoint E (0,(2 : ℝ) • V (foot E z) i)

@[simp] theorem mixed_foot_left (A B : ℕ → E → ι → E) (n : ℕ) (z : TangentModel E) (i : ι) :
    foot E (mixed A B n z (.inl i)) = A n (foot E z) i := by rw [mixed,foot_join]

@[simp] theorem mixed_foot_right (A B : ℕ → E → ι → E) (n : ℕ) (z : TangentModel E) (i : ι) :
    foot E (mixed A B n z (.inr i)) = 0 := by rw [mixed,foot_join]

@[simp] theorem mixed_vertical_right (A B : ℕ → E → ι → E) (n : ℕ) (z : TangentModel E) (i : ι) :
    vertical E (mixed A B n z (.inr i)) =
      rotation (spacing n) • B n (displaced E (spacing n) z) i := by rw [mixed,vertical_join]

section FrameLift
variable {U : Set E} {V : E → ι → E} {A B : ℕ → E → ι → E}

private theorem chordJet (hU : IsOpen U) (ha : MovingFrames U V A) (hb : MovingFrames U V B)
    (ca : ∀ n, Fits (A n) V U n) (cb : ∀ n, Fits (B n) V U n)
    (i : ι) {x : TangentModel E} (hx : foot E x ∈ U) :
    MovingJet (fun n z => (spacing n)⁻¹ •
      (B n (displaced E (spacing n) z) i - A n (foot E z) i)) x
      (fderiv ℝ (fun y => V y i) (foot E x) (vertical E x)) := by
  let f := fun y => V y i
  let L := fderiv ℝ f (foot E x)
  let D := fderiv ℝ (fderiv ℝ f) (foot E x) (vertical E x)
  refine ⟨D.comp (foot E) + L.comp (vertical E),?_⟩
  intro s z hs hz
  let p := fun k => foot E (z k)
  let q := fun k => displaced E (spacing (s k)) (z k)
  let t := fun k => spacing (s k)
  have hp : Tendsto p atTop (𝓝 (foot E x)) := ((foot E).continuous.tendsto _).comp hz
  have hq : Tendsto q atTop (𝓝 (foot E x)) := displacedPath hs hz
  have ht : Tendsto t atTop (𝓝 0) := spacing_lim.comp hs
  have ht' (k : ℕ) : 0 < t k := spacing_pos _
  have ja := ha.jet hU hx i hs hp
  have jb := hb.jet hU hx i hs hq
  have ea : ∀ᶠ k in atTop, ‖A (s k) (p k) i - f (p k)‖ ≤ t k ^ 2 ∧
      ‖fderiv ℝ (fun y => A (s k) y i) (p k) - fderiv ℝ f (p k)‖ ≤ t k ^ 2 :=
    (hp.eventually (hU.mem_nhds hx)).mono fun k hk => ca (s k) _ hk i
  have eb : ∀ᶠ k in atTop, ‖B (s k) (q k) i - f (q k)‖ ≤ t k ^ 2 ∧
      ‖fderiv ℝ (fun y => B (s k) y i) (q k) - fderiv ℝ f (q k)‖ ≤ t k ^ 2 :=
    (hq.eventually (hU.mem_nhds hx)).mono fun k hk => cb (s k) _ hk i
  have r : ContDiffAt ℝ ∞ f (foot E x) := ha.regular _ hx i
  have r' := smoothD r
  have h₁ := secantLimit (nearDiff (r.of_le (by norm_num))) r'.continuousAt hs hz
  have h₂ := secantLimit (nearDiff (r'.of_le (by norm_num))) (smoothD r').continuousAt hs hz
  have hv := perturbOne (negligible ht ht' (ea.mono fun _ h => h.1))
    (negligible ht ht' (eb.mono fun _ h => h.1)) h₁
  have hd := perturbOne (negligible ht ht' (ea.mono fun _ h => h.2))
    (negligible ht ht' (eb.mono fun _ h => h.2)) h₂
  refine ⟨?_,hv,?_⟩
  · filter_upwards [ja.diff,jb.diff] with k hk hk'
    exact (chordDerivative (x := z k) (ht' k).ne' hk hk').differentiableAt
  · refine ((compLim hd (tendsto_const_nhds (x := foot E))).add
      (compLim jb.slopes (tendsto_const_nhds (x := vertical E)))).congr' ?_
    filter_upwards [ja.diff,jb.diff] with k hk hk'
    exact (chordDerivative (x := z k) (ht' k).ne' hk hk').fderiv.symm

/-- The limit of the rotated pairs is the ordinary tangent lift, with
additional columns spanning the vertical subspace. -/
theorem pairedFrames (hU : IsOpen U) (ha : MovingFrames U V A) (hb : MovingFrames U V B)
    (ca : ∀ n, Fits (A n) V U n) (cb : ∀ n, Fits (B n) V U n) :
    MovingFrames ((foot E) ⁻¹' U) (liftedFrame V) (mixed A B) := by
  have jets (i : ι ⊕ ι) (x : TangentModel E) (hx : foot E x ∈ U) :
      MovingJet (fun n z => mixed A B n z i) x (liftedFrame V x i) := by
    cases i with
    | inl i =>
      have a := (ha.jets i _ hx).pre (y := x) (P := foot E)
        (tendsto_const_nhds (x := foot E))
      have b := (hb.jets i _ hx).pre (y := x) (P := foot E) (displaced_lim E)
      have c := chordJet hU ha hb ca cb i hx
      simpa only [mixed,liftedFrame,zero_mul,zero_smul,sub_zero] using
        (a.pair (c.sub (b.scale (spacing_lim.mul rotation_lim)))).post (joinPoint E)
    | inr i =>
      have b := (hb.jets i _ hx).pre (y := x) (P := foot E) (displaced_lim E)
      exact ((MovingJet.zero (F := E) x).pair (b.scale rotation_lim)).post (joinPoint E)
  refine ⟨?_,jets,?_⟩
  · intro x hx i
    cases i with
    | inl i =>
      have h := ha.regular _ hx i
      exact (joinPoint E).contDiff.contDiffAt.comp x
        ((h.comp x (foot E).contDiff.contDiffAt).prodMk
          (((smoothD h).comp x (foot E).contDiff.contDiffAt).clm_apply
            (vertical E).contDiff.contDiffAt))
    | inr i =>
      have h := ha.regular _ hx i
      exact (joinPoint E).contDiff.contDiffAt.comp x
        (contDiffAt_const.prodMk ((show ContDiffAt ℝ ∞ (fun _ : TangentModel E => (2 : ℝ)) x
          from contDiffAt_const).smul (h.comp x (foot E).contDiff.contDiffAt)))
  · intro x hx s z d v hs hz hd
    let p := fun k => foot E (z k)
    let q := fun k => displaced E (spacing (s k)) (z k)
    have hp : Tendsto p atTop (𝓝 (foot E x)) := ((foot E).continuous.tendsto _).comp hz
    have hq : Tendsto q atTop (𝓝 (foot E x)) := displacedPath hs hz
    obtain ⟨a,l,hl,he⟩ := ha.expand _ hx s p (fun k => foot E (d k)) (foot E v)
      hs hp (((foot E).continuous.tendsto _).comp hd)
    let w := fun k i => vertical E (mixed A B (s k) (z k) (.inl i))
    let w₀ := fun i => vertical E (liftedFrame V x (.inl i))
    have hw (i : ι) : Tendsto (fun k => w k i) atTop (𝓝 (w₀ i)) := by
      obtain ⟨_,h⟩ := jets (.inl i) x hx
      exact ((vertical E).continuous.tendsto _).comp (h s z hs hz).values
    let r := fun k => rotation (spacing (s k))
    let b := fun k => (r k)⁻¹ • (vertical E (d k) - ∑ i, a k i • w k i)
    let b₀ := (2 : ℝ)⁻¹ • (vertical E v - ∑ i, l i • w₀ i)
    have hr : Tendsto r atTop (𝓝 2) := rotation_lim.comp hs
    have hsum : Tendsto (fun k => ∑ i, a k i • w k i) atTop (𝓝 (∑ i, l i • w₀ i)) :=
      sumLim fun i => (hl i).smul (hw i)
    have hbl : Tendsto b atTop (𝓝 b₀) := (hr.inv₀ (by norm_num)).smul
      ((((vertical E).continuous.tendsto _).comp hd).sub hsum)
    obtain ⟨c,m,hm,hc⟩ := hb.expand _ hx s q b b₀ hs hq hbl
    refine ⟨fun k => Sum.elim (a k) (c k),Sum.elim l m,?_,?_⟩
    · intro i
      cases i with
      | inl i => exact hl i
      | inr i => exact hm i
    · filter_upwards [he,hc] with k hk hk'
      apply (splitModel E).injective
      apply Prod.ext
      · change foot E (∑ i, Sum.elim (a k) (c k) i • mixed A B (s k) (z k) i) = foot E (d k)
        rw [map_sum,Fintype.sum_sum_type]
        simp only [Sum.elim_inl,Sum.elim_inr,map_smul,mixed_foot_left,mixed_foot_right,
          smul_zero,Finset.sum_const_zero,add_zero]
        exact hk
      · change vertical E (∑ i, Sum.elim (a k) (c k) i • mixed A B (s k) (z k) i) = vertical E (d k)
        rw [map_sum,Fintype.sum_sum_type]
        simp only [Sum.elim_inl,Sum.elim_inr,map_smul,mixed_vertical_right]
        have hβ : (∑ i, c k i • (r k • B (s k) (q k) i)) =
            vertical E (d k) - ∑ i, a k i • w k i := by
          calc
            _ = r k • (∑ i, c k i • B (s k) (q k) i) := by
              rw [Finset.smul_sum]
              apply Finset.sum_congr rfl
              intro i _
              exact smul_comm _ _ _
            _ = _ := by rw [hk']; exact smul_inv_smul₀ (rotation_pos _).ne' _
        change (∑ i, a k i • w k i) + (∑ i, c k i • (r k • B (s k) (q k) i)) = _
        rw [hβ]; abel

end FrameLift

theorem pairSmooth (t : ℝ) (L : F × F →L[ℝ] G) {f g : E → F} {x : TangentModel E}
    (hf : ContDiffAt ℝ 2 f (foot E x)) (hg : ContDiffAt ℝ 2 g (displaced E t x)) :
    ContDiffAt ℝ 2 (fun y => L (f (foot E y),g (displaced E t y))) x :=
  L.contDiff.contDiffAt.comp x ((hf.comp x (foot E).contDiff.contDiffAt).prodMk
    (hg.comp x (displaced E t).contDiff.contDiffAt))

theorem pairDerivative (t : ℝ) (L : F × F →L[ℝ] G) {f g : E → F} {x : TangentModel E}
    (hf : ContDiffAt ℝ 2 f (foot E x)) (hg : ContDiffAt ℝ 2 g (displaced E t x)) (v : E) :
    fderiv ℝ (fun y => L (f (foot E y),g (displaced E t y))) x (horizontal E v) =
      L (fderiv ℝ f (foot E x) v,fderiv ℝ g (displaced E t x) v) := by
  have h₁ := (hf.differentiableAt (by norm_num)).hasFDerivAt.comp x (foot E).hasFDerivAt
  have h₂ := (hg.differentiableAt (by norm_num)).hasFDerivAt.comp x (displaced E t).hasFDerivAt
  have h := (L.hasFDerivAt.comp x (h₁.prodMk h₂)).fderiv
  change fderiv ℝ (fun y => L (f (foot E y),g (displaced E t y))) x = _ at h
  rw [h]
  change L (fderiv ℝ f (foot E x) (foot E (horizontal E v)),
    fderiv ℝ g (displaced E t x) (displaced E t (horizontal E v))) = _
  rw [displaced_apply E t (horizontal E v),foot_horizontal,vertical_horizontal,smul_zero,add_zero]

/-- Both marginals of the mixed trace are exact. This avoids estimating any
individual second derivative of an approximating map. -/
theorem pairTrace (A B : ℕ → E → ι → E) (n : ℕ) (L : F × F →L[ℝ] G)
    {f g : E → F} {x : TangentModel E} (hf : ContDiffAt ℝ 2 f (foot E x))
    (hg : ContDiffAt ℝ 2 g (displaced E (spacing n) x)) :
    secondTrace (mixed A B n x)
      (fun y => L (f (foot E y),g (displaced E (spacing n) y))) x =
    L (secondTrace (A n (foot E x)) f (foot E x),
       secondTrace (B n (displaced E (spacing n) x)) g (displaced E (spacing n) x)) := by
  let t := spacing n
  let b := rotation t
  let c := 1 - t * (t * b)
  have ht : t ≠ 0 := (spacing_pos n).ne'
  have hc : c ^ 2 + (t * b) ^ 2 = 1 := by
    dsimp only [c,b,rotation]
    field_simp <;> ring
  have hleft (i : ι) : displaced E t (mixed A B n x (.inl i)) =
      c • B n (displaced E t x) i := by
    rw [displaced_apply,mixed_foot_left,mixed,vertical_join]
    change A n (foot E x) i + t • (t⁻¹ • (B n (displaced E t x) i - A n (foot E x) i) -
      (t*b) • B n (displaced E t x) i) = _
    rw [smul_sub,smul_inv_smul₀ ht,smul_smul]
    dsimp only [c]
    rw [sub_smul,one_smul]
    abel
  have hright (i : ι) : displaced E t (mixed A B n x (.inr i)) =
      (t*b) • B n (displaced E t x) i := by
    rw [displaced_apply,mixed_foot_right,mixed_vertical_right,zero_add,smul_smul]
  have h₁ : ContDiffAt ℝ 2 (fun y => f (foot E y)) x :=
    hf.comp x (foot E).contDiff.contDiffAt
  have h₂ : ContDiffAt ℝ 2 (fun y => g (displaced E (spacing n) y)) x :=
    hg.comp x (displaced E (spacing n)).contDiff.contDiffAt
  rw [tracePair (mixed A B n x) L h₁ h₂,
    traceIn (mixed A B n x) (fun y => (foot E).hasFDerivAt (x := y)) hf,
    traceIn (mixed A B n x) (fun y => (displaced E (spacing n)).hasFDerivAt (x := y)) hg]
  congr 1
  apply Prod.ext
  · simp only [secondTrace,Fintype.sum_sum_type,mixed_foot_left,mixed_foot_right,
      map_zero,ContinuousLinearMap.zero_apply,Finset.sum_const_zero,add_zero]
  · change secondTrace (fun i => displaced E t (mixed A B n x i)) g (displaced E t x) = _
    unfold secondTrace
    rw [Fintype.sum_sum_type]
    simp only [hleft,hright,map_smul,ContinuousLinearMap.smul_apply,smul_smul,
      ← Finset.smul_sum,← add_smul,← pow_two,hc,one_smul] <;> rfl

end ComplexFiberBundle.Analysis.HarmonicMaps.EllipticLimit
end