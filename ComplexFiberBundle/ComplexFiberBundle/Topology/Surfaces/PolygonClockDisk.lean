import ComplexFiberBundle.Topology.Surfaces.RadialPolygonDisk
noncomputable section
open Set Metric
open scoped unitInterval
open NzLean.HolomorphicConnections.PolygonFace
open ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts.Clock
variable {g : ℕ}
open Real

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

private theorem links_rows {α : Type*} (a : α → I → RoundDisk) (w : List α)
    (v : ℕ → RoundDisk)
    (h : ∀ k (hk : k < w.length), a w[k] 0 = v k ∧ a w[k] 1 = v (k+1)) :
    Links a w (v 0) (v w.length) := by
  induction w generalizing v with
  | nil => rfl
  | cons i w ih =>
    have h₀ : a i 0 = v 0 ∧ a i 1 = v 1 := h 0 (by simp)
    rw [Links,h₀.2]
    exact ⟨h₀.1.symm,ih (fun k => v (k+1)) (fun k hk => h (k+1) (by simpa using hk))⟩

private def rimPoint (s : ℝ) : RoundDisk :=
  ⟨(Circle.exp s : ℂ),sphere_subset_closedBall (Circle.exp s).property⟩

private lemma rimPoint_continuous : Continuous rimPoint :=
  (continuous_subtype_val.comp Circle.exp.continuous).subtype_mk _

private lemma rimPoint_closed : rimPoint 0 = rimPoint (2*π) := by
  apply Subtype.ext
  exact congrArg (fun z : Circle => z.val) (show Circle.exp 0 = Circle.exp (2*π) by simp)

private lemma rimPoint_cover (z : RoundDisk) (hz : z.val ∈ sphere (0:ℂ) 1) :
    ∃ s ∈ Ico (0:ℝ) (2*π), rimPoint s = z := by
  obtain ⟨s,hs,e⟩ := (Circle.periodic_exp.image_Icc Real.two_pi_pos 0).symm ▸
    (show (⟨z.val,hz⟩ : Circle) ∈ range Circle.exp from Circle.exp_surjective _)
  rw [zero_add] at hs
  have he : rimPoint s = z := Subtype.ext (congrArg (fun y : Circle => y.val) e)
  rcases hs.2.eq_or_lt with h|h
  · exact ⟨0,⟨le_rfl,Real.two_pi_pos⟩,rimPoint_closed.trans (h ▸ he)⟩
  exact ⟨s,⟨hs.1,h⟩,he⟩

private theorem rimPoint_inside {s t : ℝ}
    (hs : s ∈ Ioo (0:ℝ) (2*π)) (ht : t ∈ Icc (0:ℝ) (2*π))
    (h : rimPoint s = rimPoint t) : s = t := by
  have he : Circle.exp s = Circle.exp t := Circle.ext (congrArg (fun y : RoundDisk => y.val) h)
  have hπ : 2*π - 0 ≤ 2*π := by simp
  by_cases h₀ : t = 0
  · exact Circle.exp_injOn_Ico hπ ⟨hs.1.le,hs.2⟩
      ⟨ht.1,h₀.symm ▸ Real.two_pi_pos⟩ he
  exact Circle.exp_injOn_Ioc hπ ⟨hs.1,hs.2.le⟩ ⟨lt_of_le_of_ne ht.1 (Ne.symm h₀),ht.2⟩ he

private lemma index_identified {i j : ℕ} {s t : I}
    (hs : s.val ∈ Ioo (0:ℝ) 1) (he : (i:ℝ) + s.val = (j:ℝ) + t.val) :
    i = j := by
  rcases lt_trichotomy i j with h|h|h
  · have hij : (i:ℝ) + 1 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt h)
    linarith [hs.2,t.property.1]
  · exact h
  · have hji : (j:ℝ) + 1 ≤ i := by exact_mod_cast (Nat.succ_le_of_lt h)
    linarith [hs.1,t.property.2]

/-- The equal-angle arcs follow the order of the word and traverse
the unit circle counterclockwise, including for a two-letter word. -/
private theorem frameFormula {α : Type*} [DecidableEq α] {w : List α} (hn : w.Nodup)
    (hl : 2 ≤ w.length) :
    ∃ a, Frame w a ∧ ∀ i ∈ w, ∀ t : I, (a i t).val = (Circle.exp (2*π / w.length * ((w.idxOf i : ℝ)+t.val)) : ℂ) := by
  classical
  let c : ℝ := 2 * π / w.length
  have hlen : 1 < (w.length : ℝ) := by exact_mod_cast (show 1 < w.length from hl)
  have hlen' := zero_lt_one.trans hlen
  have hc : 0 < c := div_pos Real.two_pi_pos hlen'
  have hprod : c * w.length = 2*π := div_mul_cancel₀ _ hlen'.ne'
  have hstep : c < 2*π := by
    simpa [hprod] using (mul_lt_mul_of_pos_left hlen hc)
  let θ (i : α) (t : I) := c * ((w.idxOf i : ℝ) + t.val)
  let a (i : α) (t : I) := rimPoint (θ i t)
  have hcont (i : α) : Continuous (θ i) := by unfold θ; fun_prop
  have hmono (i : α) : StrictMono (θ i) := fun s t h =>
    mul_lt_mul_of_pos_left (add_lt_add_right (show s.val < t.val from h) _) hc
  have hindex {i : α} (hi : i ∈ w) : (w.idxOf i : ℝ) + 1 ≤ w.length := by
    exact_mod_cast (Nat.succ_le_of_lt (List.idxOf_lt_length_iff.mpr hi))
  have hbd {i : α} (hi : i ∈ w) (t : I) : θ i t ∈ Icc (0:ℝ) (2*π) := by
    refine ⟨mul_nonneg hc.le (add_nonneg (Nat.cast_nonneg _) t.property.1),?_⟩
    exact (mul_le_mul_of_nonneg_left
      ((add_le_add le_rfl t.property.2).trans (hindex hi)) hc.le).trans_eq hprod
  have hstart {i : α} (hi : i ∈ w) : θ i 0 ∈ Ico (0:ℝ) (2*π) :=
    ⟨(hbd hi _).1,(hmono i (show (0:I) < 1 from
      unitInterval.pos_iff_ne_zero.mpr one_ne_zero)).trans_le (hbd hi _).2⟩
  refine ⟨a,?_,fun _ _ _ => rfl⟩
  refine ⟨fun i _ => rimPoint_continuous.comp (hcont i),?_,
    fun i _ t => (Circle.exp (θ i t)).property,?_,?_,?_,?_⟩
  · intro i _ s t he
    have hm : θ i 1 - θ i 0 < 2*π := by
      change c * ((w.idxOf i : ℝ)+1) - c * ((w.idxOf i : ℝ)+0) < 2*π
      simp only [add_zero,mul_add,mul_one]
      linarith
    have ht (x : I) : θ i x ∈ Icc (θ i 0) (θ i 1) :=
      ⟨(hmono i).monotone unitInterval.nonneg',(hmono i).monotone unitInterval.le_one'⟩
    exact (hmono i).injective (Circle.exp_injOn_Icc hm (ht s) (ht t)
      (Circle.ext (congrArg (fun y : RoundDisk => y.val) he)))
  · intro z hz
    obtain ⟨s,hs,he⟩ := rimPoint_cover z hz
    let k := ⌊s/c⌋₊
    have hs' := div_nonneg hs.1 hc.le
    have hk : k < w.length := (Nat.floor_lt hs').mpr
      ((div_lt_iff₀ hc).mpr (by rw [mul_comm,hprod]; exact hs.2))
    let t : I := ⟨s/c - k,sub_nonneg.mpr (Nat.floor_le hs'),
      by have h : s/c < (k:ℝ) + 1 := Nat.lt_floor_add_one _; linarith⟩
    refine ⟨w[k],List.getElem_mem hk,t,?_⟩
    have ht : θ w[k] t = s := by
      change c * ((w.idxOf w[k] : ℝ) + (s/c - k)) = s
      rw [hn.idxOf_getElem k hk,add_sub_cancel,mul_div_cancel₀ s hc.ne']
    exact (congrArg rimPoint ht).trans he
  · intro i hi j hj s t hs he
    have h₁ : θ i s ∈ Ioo (0:ℝ) (2*π) :=
      ⟨(hbd hi 0).1.trans_lt (hmono i (show 0 < s from hs.1)),
        (hmono i (show s < 1 from hs.2)).trans_le (hbd hi 1).2⟩
    have h₂ := rimPoint_inside h₁ (hbd hj t) he
    exact (List.idxOf_inj hi).mp (index_identified hs (t:=t) (mul_left_cancel₀ hc.ne' h₂))
  · intro i hi j hj he
    have hr : θ i 0 = θ j 0 := Circle.exp_injOn_Ico (by simp)
      (hstart hi) (hstart hj) (Circle.ext (congrArg (fun y : RoundDisk => y.val) he))
    simp only [θ,add_left_inj,mul_right_inj' hc.ne'] at hr
    exact (List.idxOf_inj hi).mp (Nat.cast_injective (R:=ℝ) hr)
  · let v : ℕ → RoundDisk := fun k => rimPoint (c * k)
    have h₀ : v w.length = v 0 := by
      simp only [v,hprod,Nat.cast_zero,mul_zero]
      exact rimPoint_closed.symm
    have h : Links a w (v 0) (v w.length) := by
      apply links_rows
      intro k hk
      simp [a,θ,v,hn.idxOf_getElem k hk]
    exact ⟨v 0,h₀ ▸ h⟩

private lemma links_order {α : Type*} (a : α → I → RoundDisk)
    {w : List α} {x y : RoundDisk} (h : Links a w x y)
    (k : ℕ) (hk : k < w.length) :
    (k = 0 → x = a w[k] 0) ∧
    (∀ hk' : k+1 < w.length, a w[k] 1 = a w[k+1] 0) ∧
    (k+1 = w.length → a w[k] 1 = y) := by
  induction w generalizing x k with
  | nil => simp at hk
  | cons i w ih =>
    rw [Links] at h
    cases k with
    | zero =>
      refine ⟨fun _ => h.1,?_,?_⟩
      · intro hk'
        have hw : 0 < w.length := by simpa using hk'
        exact (ih h.2 0 hw).1 rfl
      intro he
      cases w with
      | nil => exact h.2
      | cons => simp at he
    | succ k =>
      have hw : k < w.length := by simpa using hk
      have ht := ih h.2 k hw
      refine ⟨by simp,fun hk' => ?_,fun hlast => ?_⟩
      · exact ht.2.1 (by simpa using hk')
      · exact ht.2.2 (by simpa using hlast)

private def sideOrdinal (i : Side g) : ℕ := 4*i.1.val + i.2.val

private lemma sideOrdinal_lt (i : Side g) : sideOrdinal i < 4 * max g 1 := by
  have hb : i.1.val < max g 1 := i.1.isLt
  have hj : i.2.val < 4 := i.2.isLt
  unfold sideOrdinal
  omega

private lemma sideOrdinal_next (i : Side g) :
    sideOrdinal (nextSide i) =
      if sideOrdinal i + 1 < 4 * max g 1 then sideOrdinal i + 1 else 0 := by
  rcases i with ⟨b,j⟩
  have hb : b.val < max g 1 := b.isLt
  have h₄ : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases h₄ j with rfl|rfl|rfl|rfl
  · change 4*b.val + 1 = if 4*b.val + 0 + 1 < 4 * max g 1 then 4*b.val + 0 + 1 else 0
    rw [ite_eq_left (by omega)]
  · change 4*b.val + 2 = if 4*b.val + 1 + 1 < 4 * max g 1 then 4*b.val + 1 + 1 else 0
    rw [ite_eq_left (by omega)]
  · change 4*b.val + 3 = if 4*b.val + 2 + 1 < 4 * max g 1 then 4*b.val + 2 + 1 else 0
    rw [ite_eq_left (by omega)]
  · change 4*(advance b).val + 0 =
      if 4*b.val + 3 + 1 < 4 * max g 1 then 4*b.val + 3 + 1 else 0
    by_cases h : b.val + 1 < max g 1
    · have he : (advance b).val = b.val+1 := by simp only [advance,ite_eq_left h]
      rw [he,ite_eq_left (by omega)]
      omega
    · have he : (advance b).val = 0 := by simp only [advance,ite_eq_right h]
      rw [he,ite_eq_right (by omega)]

private def enumerateSides (g : ℕ) (i : Fin (4 * max g 1)) : Side g :=
  (⟨i.val/4,by omega⟩,⟨i.val%4,by omega⟩)

private lemma enumerate_ordinal (i : Side g) :
    enumerateSides g ⟨sideOrdinal i,sideOrdinal_lt i⟩ = i := by
  have hj : i.2.val < 4 := i.2.isLt
  apply Prod.ext
  · apply Fin.ext
    change (4 * i.1.val + i.2.val) / 4 = i.1.val
    omega
  · apply Fin.ext
    change (4 * i.1.val + i.2.val) % 4 = i.2.val
    omega

private lemma enum_inj (g : ℕ) : Function.Injective (enumerateSides g) := by
  intro i j he
  have h : i.val/4 = j.val/4 := congrArg (fun k : Side g => k.1.val) he
  have h' : i.val%4 = j.val%4 := congrArg (fun k : Side g => k.2.val) he
  exact Fin.ext (by omega)

/-- A counterclockwise equal subdivision exists for every genus,
with four sides when g is zero. Each side retains its affine parameter. -/
theorem polygonClockDisk (g : ℕ) :
    ∃ (a : Side g → I → RoundDisk) (e : NzLean.HolomorphicConnections.PolygonFace.Disk g ≃ₜ RoundDisk),
      (∀ i, ∀ t : I, (a i t).val = (Circle.exp
        (((4 * (i.1.val : ℝ) + i.2.val + t.val) / (4 * (max g 1 : ℕ))) * (2 * π)) : ℂ)) ∧
      (∀ z : RoundDisk, z.val ∈ sphere (0:ℂ) 1 → ∃ i t, a i t = z) ∧
      (∀ i t, e (sidePoint i t).val = a i t) ∧ ∀ x, ‖(e x).val‖ = 1 - x.val none := by
  let w := List.ofFn (enumerateSides g)
  have hw : w.length = 4 * max g 1 := List.length_ofFn
  have hn : w.Nodup := List.nodup_ofFn.mpr (enum_inj g)
  have hm (i : Side g) : i ∈ w := List.mem_ofFn.mpr ⟨_,enumerate_ordinal i⟩
  have hget (k : ℕ) (hk : k < w.length) (i : Side g) (he : k = sideOrdinal i) :
      w[k] = i := by
    subst k
    unfold w
    rw [List.getElem_ofFn]
    exact enumerate_ordinal i
  obtain ⟨a,ha,hθ⟩ := frameFormula hn (by omega)
  obtain ⟨z,hz⟩ := ha.closes
  have hj (i : Side g) : a i 1 = a (nextSide i) 0 := by
    have hi : sideOrdinal i < w.length := by rw [hw]; exact sideOrdinal_lt i
    have hl := links_order a hz (sideOrdinal i) hi
    by_cases h : sideOrdinal i + 1 < 4 * max g 1
    · have hk : sideOrdinal i + 1 < w.length := by rwa [hw]
      have he := hl.2.1 hk
      rw [hget _ hi i rfl,hget _ hk (nextSide i) (by rw [sideOrdinal_next,ite_eq_left h])] at he
      exact he
    have h₀ : 0 < w.length := by omega
    have h₁ := hl.2.2 (by omega)
    have h₂ := (links_order a hz 0 h₀).1 rfl
    rw [hget _ hi i rfl] at h₁
    rw [hget _ h₀ (nextSide i) (by rw [sideOrdinal_next,ite_eq_right h])] at h₂
    exact h₁.trans h₂
  have hcov (p : RoundDisk) (hp : p.val ∈ sphere (0:ℂ) 1) : ∃ i t, a i t = p := by
    obtain ⟨i,_,t,he⟩ := ha.cover p hp
    exact ⟨i,t,he⟩
  have hc := fun i => ha.continuous i (hm i)
  have hi := fun i => ha.injective i (hm i)
  have hb := fun i => ha.on_circle i (hm i)
  have hs := fun i j => ha.separate i (hm i) j (hm j)
  have ht := fun i j => ha.starts i (hm i) j (hm j)
  obtain ⟨e,he⟩ := polygonRadialDisk a hc hi hb hcov hs ht hj
  refine ⟨a,e,?_,hcov,he⟩
  intro i t
  rw [hθ i (hm i) t]
  have idx : w.idxOf i = sideOrdinal i := by
    have h : sideOrdinal i < w.length := by rw [hw]; exact sideOrdinal_lt i
    have heq := hn.idxOf_getElem (sideOrdinal i) h
    rw [hget _ h i rfl] at heq
    exact heq
  rw [idx, hw]
  simp only [sideOrdinal,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  apply congrArg (fun z : ℝ => (Circle.exp z : ℂ))
  ring

end ComplexFiberBundle.Topology.Surfaces.DiskCuts.Clock
end
