import NonlinearBKNMorphism.Geometry.ParallelTransport.VerticalScalarData

/-! # A sequence of actual smooth tensors on shrinking coordinate balls -/

noncomputable section
open Set Metric Filter
open scoped ContDiff Topology

namespace NzLean.HolomorphicConnections.RealBundleTransport.Beltrami

variable {n m : ℕ} {C P h a H : ℕ → ℝ} {D : ℝ} {U : Set (TotalModel n m)}
    {J : Field n m} {p : TotalModel n m}

theorem initial_neighborhood (ho : IsOpen U) (hJ : ContDiffOn ℝ ∞ J U)
    (hs : ∀ q ∈ U, ∀ v, J q (J q v) = -v)
    (hn : ∀ q ∈ U, ∀ v w, verticalNijenhuis J q v w = 0)
    (e : FiberEquiv m) (r : ℝ)
    (hV : ∀ x : TotalModel n m, ‖x‖ ≤ 1 → p + r • act e.symm x ∈ U)
    {δ : ℝ} (hj : StandardGraph (fun x => rotate e J (act e p + r • x)) 17 δ) :
    ∃ W, IsOpen W ∧ closedBall 0 1 ⊆ W ∧
      IntegrableField (fun x => rotate e J (act e p + r • x)) W := by
  let f := fun x : TotalModel n m => act e p + r • x
  let V := (fun x => p + r • act e.symm x) ⁻¹' U
  let L := fun x => rotate e J (f x)
  have op : IsOpen V := ho.preimage (by fun_prop)
  have sub (x) (hx : x ∈ V) : act e.symm (f x) ∈ U := by
    unfold f
    rw [map_add,act_back,map_smul]
    exact hx
  have sm (x) (hx : x ∈ V) : ContDiffAt ℝ ∞ (rotate e J) (f x) :=
    rotate_smooth e (hJ.contDiffAt (ho.mem_nhds (sub x hx)))
  have sl (x) (hx : x ∈ V) : ContDiffAt ℝ ∞ L x :=
    (sm x hx).comp x (show ContDiffAt ℝ ∞ f x by unfold f; fun_prop)
  let W := V ∩ {x | (frame (standard m) (L x)).IsInvertible}
  refine ⟨W,?_,?_,?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact inter_mem (op.mem_nhds hx.1)
      ((smoothFrame (standard m) (sl x hx.1)).continuousAt.eventually hx.2.eventually_nhds)
  · intro x hx
    rw [mem_closedBall,dist_zero_right] at hx
    exact ⟨hV _ hx,(hj.2.2 x hx).2.2.2.1⟩
  · intro x hx
    refine ⟨sl x hx.1,rotate_square e (hs _ (sub x hx.1)),?_,hx.2⟩
    intro v w
    have he := rotate_nijenhuis (x := f x) e
      (hJ.contDiffAt (ho.mem_nhds (sub x hx.1))) (hn _ (sub x hx.1)) v w
    have eq : verticalNijenhuis L x v w = r • verticalNijenhuis (rotate e J) (f x) v w := by
      have hp := (sm x hx.1).differentiableAt (by simp)
      unfold f at hp
      unfold L f verticalNijenhuis
      simp only [dilation_derivative hp,smul_apply,map_smul,
        ← smul_sub,← smul_add]
    rw [he,smul_zero] at eq
    exact eq

structure Ready (J : Field n m) (a H : ℕ → ℝ) (i : ℕ) : Prop where
  localField : ∃ U : Set (TotalModel n m), IsOpen U ∧ closedBall 0 (radius i) ⊆ U ∧
    IntegrableField J U
  low : ∀ x ∈ closedBall (0:TotalModel n m) (radius i), JetAt 1 (a i) (coeff J) x
  high : ∀ x ∈ closedBall (0:TotalModel n m) (radius i), JetAt 17 (H i) (coeff J) x

theorem initial_ready {δ : ℝ} (hs : StandardGraph J 17 δ)
    (hv : ∃ V, IsOpen V ∧ closedBall 0 1 ⊆ V ∧ IntegrableField J V)
    (ha : δ ≤ a 0) (hh : δ ≤ H 0) : Ready J a H 0 := by
  have hz : radius 0 = 1 := by norm_num [radius]
  constructor
  · simpa only [hz] using hv
  · intro x hx i hi
    rw [hz,mem_closedBall,dist_zero_right] at hx
    exact ((hs.2.1.2 x hx).2.2.1 i (hi.trans (by decide))).le.trans ha
  · intro x hx i hi
    rw [hz,mem_closedBall,dist_zero_right] at hx
    exact ((hs.2.1.2 x hx).2.2.1 i hi).le.trans hh


def TameOperator (n m : ℕ) (C : ℕ → ℝ) (D : ℝ) (P : ℕ → ℝ) : Prop :=
      ∀ (U : Set (TotalModel n m)) (R : ℝ), IsOpen U → closedBall 0 R ⊆ U →
      ∀ J : Field n m, IntegrableField J U →
      ∀ (s r b : ℝ), 0 ≤ s → 1/2 ≤ r → r < b → b ≤ 1 →
      ∀ (k : ℕ) (h : ℝ), 0 < h → b + k*h < R →
      ∀ (a H : ℝ), 0 ≤ a → a ≤ 1 → 0 ≤ H →
      (∀ x ∈ closedBall (0:TotalModel n m) R, JetAt 1 a (coeff J) x) →
      (∀ x ∈ closedBall (0:TotalModel n m) R, JetAt (k+1) H (coeff J) x) →
      let d := rate C r b m 2 * (smoothingCost h D k * a)
      let p := firstCost C m k r b h D a H
      d ≤ 1/4 → s+d < r →
      ∃ B u v e, SmoothedCorrection C D k r b R h a H (coeff J) B u v ∧
        ControlledImage s r a d p J u e ∧
        ∀ j : ℕ, 0 < j → ∀ M : ℝ, 0 ≤ M →
        (∀ x ∈ closedBall (0:TotalModel n m) R, JetAt (j+1) M (coeff J) x) →
        ∀ x ∈ closedBall 0 s,
          JetAt (j+1) (P j * highCost C m k j s r b h D d M)
            (coeff (transported J u e)) x

structure Step (C : ℕ → ℝ) (D : ℝ) (P h a H : ℕ → ℝ) (i : ℕ)
    (J K : Field n m) (u : TotalModel n m → Coord m)
    (e : OpenPartialHomeomorph (TotalModel n m) (TotalModel n m)) : Prop where
  smooth : ContDiff ℝ ∞ u
  change : K = transported J u e
  image : ControlledImage (radius (i+1)) (innerRadius i) (a i)
    (stepD C m D i (h i) (a i)) (stepP C m D i (h i) (a i) (H i)) J u e
  gain : ∀ j : ℕ, ∀ M : ℝ, 0 ≤ M →
    (∀ x ∈ closedBall (0:TotalModel n m) (radius i), JetAt j M (coeff J) x) →
    ∀ x, ‖x‖ ≤ innerRadius i →
      JetAt (j+1) (rate C (innerRadius i) (outerRadius i) m (j+1) *
        (smoothingCost (h i) D 16 * M)) u x
  bound : ∀ j : ℕ, 0 < j → ∀ M : ℝ, 0 ≤ M →
    (∀ x ∈ closedBall (0:TotalModel n m) (radius i), JetAt (j+1) M (coeff J) x) →
    ∀ x ∈ closedBall 0 (radius (i+1)), JetAt (j+1)
      (P j * highCost C m 16 j (radius (i+1)) (innerRadius i) (outerRadius i)
        (h i) D (stepD C m D i (h i) (a i)) M) (coeff K) x


theorem advance (op : TameOperator n m C D P) (sch : ScalarSchedule C m D P h a H)
    (i : ℕ) (h₀ : Ready J a H i) :
    ∃ K u e, Ready K a H (i+1) ∧ Step C D P h a H i J K u e := by
  obtain ⟨U,ho,hc,hJ⟩ := h₀.localField
  obtain ⟨s₀,rs,rb,br,br'⟩ := radius_bounds i
  have hh := sch.pos i
  have al : 0 ≤ a i := by rw [sch.low]; positivity
  have au : a i ≤ 1 := by rw [sch.low]; exact pow_le_one₀ hh.le (sch.small i)
  have hl : 0 ≤ H i := by rw [sch.high]; positivity
  obtain ⟨_,u,_,e,app,im,bd⟩ := op U _ ho hc J hJ _ _ _ (by linarith : 0 ≤ radius (i+1))
    ((s₀.trans rs).le) rb (br.le.trans br') 16 _ hh (sch.space i)
    _ _ al au hl h₀.low h₀.high (sch.quarter i) (sch.margin i)
  refine ⟨transported J u e,u,e,?_,app.vector.smooth,rfl,im,app.gain,bd⟩
  exact ⟨⟨e.target,e.open_target,im.covered,im.field⟩,
    fun x hx => (im.bound x (im.covered hx)).raise (sch.lowStep i),
    fun x hx => (bd 16 (by decide) _ hl h₀.high x hx).raise (sch.highStep i)⟩


structure Iteration (C : ℕ → ℝ) (D : ℝ) (P h a H : ℕ → ℝ)
    (J : ℕ → Field n m) (u : ℕ → TotalModel n m → Coord m)
    (e : ℕ → OpenPartialHomeomorph (TotalModel n m) (TotalModel n m)) : Prop where
  schedule : ScalarSchedule C m D P h a H
  cost : ∀ j, 1 ≤ P j
  ready : ∀ i, Ready (J i) a H i
  step : ∀ i, Step C D P h a H i (J i) (J (i+1)) (u i) (e i)

theorem iterate_ready (op : TameOperator n m C D P)
    (sch : ScalarSchedule C m D P h a H) (hp : ∀ j, 1 ≤ P j) (h₀ : Ready J a H 0) :
    ∃ K u e, K 0 = J ∧ Iteration C D P h a H K u e := by
  let S := fun i => {K : Field n m // Ready K a H i}
  have aux (i : ℕ) (X : S i) :
      ∃ Y : S (i+1), ∃ u e, Step C D P h a H i X.val Y.val u e := by
    obtain ⟨K,u,e,hK,h⟩ := advance op sch i X.property
    exact ⟨⟨K,hK⟩,u,e,h⟩
  choose next hn using aux
  let Q : ∀ i, S i := Nat.rec (motive := S) ⟨J,h₀⟩ next
  have aux' (i : ℕ) :
      ∃ u e, Step C D P h a H i (Q i).val (Q (i+1)).val u e := hn i (Q i)
  choose u e he using aux'
  exact ⟨fun i => (Q i).val,u,e,rfl,sch,hp,fun i => (Q i).property,he⟩

theorem iterate_normalized (op : TameOperator n m C D P)
    (sch : ScalarSchedule C m D P h a H) (hP : ∀ j, 1 ≤ P j)
    (ho : IsOpen U) (hp : p ∈ U) (hJ : ContDiffOn ℝ ∞ J U)
    (hs : ∀ q ∈ U, ∀ v, J q (J q v) = -v)
    (hn : ∀ q ∈ U, ∀ v w, verticalNijenhuis J q v w = 0) :
    ∃ (c : FiberEquiv m) (r : ℝ) (K : ℕ → Field n m) (u : ℕ → TotalModel n m → Coord m)
      (e : ℕ → OpenPartialHomeomorph (TotalModel n m) (TotalModel n m)), 0 < r ∧
      (∀ x : TotalModel n m, ‖x‖ ≤ 1 → p + r • act c.symm x ∈ U) ∧
      K 0 = (fun x => rotate c J (act c p + r • x)) ∧
      Iteration C D P h a H K u e := by
  have hd : 0 < min (a 0) (H 0) := by
    rw [sch.low,sch.high]
    have := sch.pos 0
    positivity
  obtain ⟨c,r,hr,_,sub,h₀⟩ := verticalStandardCoordinates ho hp hJ hs hn 17 hd
  have h₁ := initial_ready h₀ (initial_neighborhood ho hJ hs hn c r sub h₀)
    (min_le_left _ _) (min_le_right _ _)
  obtain ⟨K,u,e,hK,hi⟩ := iterate_ready op sch hP h₁
  exact ⟨c,r,K,u,e,hr,sub,hK,hi⟩


end NzLean.HolomorphicConnections.RealBundleTransport.Beltrami
