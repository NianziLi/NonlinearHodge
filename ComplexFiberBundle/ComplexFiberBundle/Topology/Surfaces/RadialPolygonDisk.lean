import ComplexFiberBundle.Topology.Surfaces.PolygonSurfacePointMotion
import ComplexFiberBundle.Topology.Surfaces.RegularDiskFrame
import Mathlib.Data.List.FinRange

noncomputable section
open Set Metric
open scoped unitInterval
open NzLean.HolomorphicConnections.PolygonFace
open ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {g : ℕ}

/-- The radius r fixes the central coordinate. On the boundary the
remaining two coordinates are exactly the original side parameter. -/
private def sector (p : Side g × I × I) : Fan g :=
  ⟨tri p.1 (p.2.2.val * (1 - p.2.1.val)) (p.2.2.val * p.2.1.val),p.1,_,_,
    mul_nonneg p.2.2.property.1 (sub_nonneg.mpr p.2.1.property.2),
    mul_nonneg p.2.2.property.1 p.2.1.property.1,by
      rw [← mul_add,sub_add_cancel,mul_one]
      exact p.2.2.property.2,rfl⟩

private lemma sector_continuous : Continuous (sector (g:=g)) := by
  unfold sector
  apply Continuous.subtype_mk
  apply continuous_pi
  intro k
  let f := fun i : Side g => fun q : I × I =>
    tri i (q.2.val * (1-q.1.val)) (q.2.val*q.1.val) k
  have h (i : Side g) : Continuous (f i) := by
    simp only [f,tri]
    split_ifs <;> fun_prop
  exact continuous_prod_of_discrete_left.mpr h

private lemma sector_radius (i : Side g) (s r : I) :
    (sector (i,s,r)).val none = 1 - r.val := by
  simp only [sector,tri_center]
  ring

private lemma sector_scale (i : Side g) (s r : I) (k : Side g) :
    (sector (i,s,r)).val (some k) = r.val * (edge i s).val (some k) := by
  simp only [sector,edge,tri,reduceCtorEq,ite_false]
  split_ifs <;> ring

private theorem sector_surjective : Function.Surjective (sector (g:=g)) := by
  rintro ⟨x,i,a,b,ha,hb,hab,rfl⟩
  let r : I := ⟨a+b,add_nonneg ha hb,hab⟩
  rcases (add_nonneg ha hb).eq_or_lt with h|h
  · have ha' : a = 0 := by linarith
    have hb' : b = 0 := by linarith
    refine ⟨(i,0,0),Subtype.ext ?_⟩
    change tri i (0*(1-0)) (0*0) = tri i a b
    rw [ha',hb',zero_mul,zero_mul]
  let s : I := ⟨b/(a+b),div_nonneg hb h.le,
    (div_le_one h).mpr (le_add_of_nonneg_left ha)⟩
  refine ⟨(i,s,r),Subtype.ext ?_⟩
  have e : r.val * s.val = b := mul_div_cancel₀ b h.ne'
  have e' : r.val * (1-s.val) = a := by
    rw [mul_sub,mul_one,e]
    exact add_sub_cancel_right a b
  change tri i (r.val*(1-s.val)) (r.val*s.val) = tri i a b
  rw [e,e']

private theorem sector_fiber (i j : Side g) (s t r u : I) :
    sector (i,s,r) = sector (j,t,u) ↔ r = u ∧ (r = 0 ∨ edge i s = edge j t) := by
  constructor
  · intro h
    have h' := congrArg (fun v : Fan g => v.val none) h
    rw [sector_radius,sector_radius] at h'
    have hr : r = u := Subtype.ext (show r.val = u.val from by linarith)
    subst u
    refine ⟨rfl,?_⟩
    by_cases hz : r = 0
    · exact Or.inl hz
    right
    apply Subtype.ext
    funext k
    cases k with
    | none => simp [edge]
    | some k =>
      have he := congrArg (fun v : Fan g => v.val (some k)) h
      rw [sector_scale,sector_scale] at he
      exact mul_left_cancel₀ (show r.val ≠ 0 from fun he => hz (Subtype.ext he)) he
  · rintro ⟨rfl,he⟩
    apply Subtype.ext
    funext k
    cases k with
    | none => rw [sector_radius,sector_radius]
    | some k =>
      rw [sector_scale,sector_scale]
      rcases he with rfl|he
      · simp
      · rw [he]

lemma diskSide_edge (i : Side g) (s : I) :
    diskFanHomeomorph g (sidePoint i s).val = edge i s := by
  apply Subtype.ext
  funext k
  change alongSide i s k = tri i (1-s.val) s.val k
  simp only [alongSide,corner,basisPoint,tri]
  split_ifs <;> ring

private lemma edge_start (i j : Side g) (h : edge i 0 = edge j 0) : i = j := by
  have h' := congrArg (fun v : Fan g => v.val (some i)) h
  by_contra hij
  simp [edge,tri,hij] at h'

private lemma edge_comparison
    (a : Side g → I → RoundDisk)
    (hi : ∀ i, Function.Injective (a i))
    (hsep : ∀ i j (s t : I), s.val ∈ Ioo (0:ℝ) 1 → a i s = a j t → i = j)
    (hstart : ∀ i j, a i 0 = a j 0 → i = j)
    (hclose : ∀ i, a i 1 = a (nextSide i) 0)
    (i j : Side g) (s t : I) : a i s = a j t ↔ edge i s = edge j t := by
  have move (k : Side g) (v : I) :
      ∃ k' v', v' ≠ (1:I) ∧ a k v = a k' v' ∧ edge k v = edge k' v' := by
    by_cases hv : v = 1
    · subst v
      exact ⟨nextSide k,0,zero_ne_one,hclose k,edge_next k⟩
    exact ⟨k,v,hv,rfl,rfl⟩
  obtain ⟨k,x,hx,ha,he⟩ := move i s
  obtain ⟨l,y,hy,hb,hf⟩ := move j t
  rw [ha,hb,he,hf]
  have interior (v : I) (h₁ : v ≠ 1) (h₀ : v ≠ 0) : v.val ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_of_le_of_ne v.property.1 (fun h => h₀ (Subtype.ext h.symm)),
      lt_of_le_of_ne v.property.2 (fun h => h₁ (Subtype.ext h))⟩
  by_cases h₀ : x = 0 ∧ y = 0
  · obtain ⟨rfl,rfl⟩ := h₀
    constructor
    · intro h
      rw [hstart k l h]
    · intro h
      rw [edge_start k l h]
  constructor
  · intro h
    have e : k = l := by
      by_cases h' : x = 0
      · exact (hsep l k y x (interior y hy fun hy' => h₀ ⟨h',hy'⟩) h.symm).symm
      exact hsep k l x y (interior x hx h') h
    subst l
    rw [hi k h]
  · intro h
    have h' : k = l ∧ x = y := by
      by_cases h' : x = 0
      · have h'' := edge_inj l k y x (fun hy' => h₀ ⟨h',hy'⟩) hy h.symm
        exact ⟨h''.1.symm,h''.2.symm⟩
      exact edge_inj k l x y h' hx h
    rw [h'.1,h'.2]

/-- The geometric polygonal disk has a radial homeomorphism to the
closed unit disk extending each specified side parametrization exactly.
The norm is one minus the barycentric coordinate of the cone point. -/
theorem polygonRadialDisk (a : Side g → I → RoundDisk)
    (hc : ∀ i, Continuous (a i)) (hi : ∀ i, Function.Injective (a i))
    (hb : ∀ i t, (a i t).val ∈ sphere (0:ℂ) 1)
    (hcov : ∀ z : RoundDisk, z.val ∈ sphere (0:ℂ) 1 → ∃ i t, a i t = z)
    (hsep : ∀ i j (s t : I), s.val ∈ Ioo (0:ℝ) 1 → a i s = a j t → i = j)
    (hstart : ∀ i j, a i 0 = a j 0 → i = j)
    (hclose : ∀ i, a i 1 = a (nextSide i) 0) :
    ∃ e : NzLean.HolomorphicConnections.PolygonFace.Disk g ≃ₜ RoundDisk, (∀ i t, e (sidePoint i t).val = a i t) ∧
      ∀ x, ‖(e x).val‖ = 1 - x.val none := by
  have hnorm (i : Side g) (t r : I) : ‖r.val • (a i t).val‖ = r.val := by
    rw [norm_smul,Real.norm_of_nonneg r.property.1,
      mem_sphere_zero_iff_norm.mp (hb i t),mul_one]
  let A : Side g × I × I → RoundDisk := fun p => ⟨p.2.2.val • (a p.1 p.2.1).val,
    mem_closedBall_zero_iff.mpr ((hnorm p.1 p.2.1 p.2.2).le.trans p.2.2.property.2)⟩
  have hct : Continuous A := by
    apply continuous_prod_of_discrete_left.mpr
    intro i
    exact (continuous_snd.subtype_val.smul
      ((hc i).comp continuous_fst).subtype_val).subtype_mk _
  have hbij (x y : Side g × I × I) : sector x = sector y ↔ A x = A y := by
    rcases x with ⟨i,s,r⟩
    rcases y with ⟨j,t,u⟩
    rw [sector_fiber,← edge_comparison a hi hsep hstart hclose]
    constructor
    · rintro ⟨rfl,h⟩
      apply Subtype.ext
      change r.val • (a i s).val = r.val • (a j t).val
      rcases h with rfl | h
      · simp
      · rw [h]
    intro h
    have he : r.val • (a i s).val = u.val • (a j t).val := congrArg Subtype.val h
    have hr : r = u := Subtype.ext (by rw [← hnorm i s r,he,hnorm])
    subst u
    refine ⟨rfl,?_⟩
    by_cases hz : r = 0
    · exact Or.inl hz
    have hr' : r.val ≠ 0 := fun h => hz (Subtype.ext h)
    right
    have hh := congrArg (fun z : ℂ => r.val⁻¹ • z) he
    change r.val⁻¹ • (r.val • (a i s).val) = r.val⁻¹ • (r.val • (a j t).val) at hh
    rw [inv_smul_smul₀ hr',inv_smul_smul₀ hr'] at hh
    exact Subtype.ext hh
  have hsurj : Function.Surjective A := by
    intro z
    obtain ⟨v,hv,hvz⟩ :
        ∃ v : RoundDisk, v.val ∈ sphere (0:ℂ) 1 ∧ ‖z.val‖ • v.val = z.val := by
      by_cases hz : z.val = 0
      · exact ⟨a (firstBlock g,0) 0,hb _ _,by simp [hz]⟩
      have h0 := norm_ne_zero_iff.mpr hz
      have h₁ : ‖z.val‖⁻¹ • z.val ∈ sphere (0:ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg
          (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ h0]
      exact ⟨⟨_,sphere_subset_closedBall h₁⟩,h₁,smul_inv_smul₀ h0 _⟩
    obtain ⟨i,t,rfl⟩ := hcov v hv
    exact ⟨(i,t,⟨‖z.val‖,norm_nonneg _,mem_closedBall_zero_iff.mp z.property⟩),
      Subtype.ext hvz⟩
  have hs := sector_surjective (g:=g)
  obtain ⟨s,hs'⟩ := hs.hasRightInverse
  let F := A ∘ s
  have hF (p) : F (sector p) = A p := (hbij _ _).mp (hs' (sector p))
  have hcont : Continuous F := by
    have hp := sector_continuous (g:=g)
    rw [(hp.isClosedMap.isQuotientMap hp hs).continuous_iff,
      show F ∘ sector = A from funext hF]
    exact hct
  have hbij' : Function.Bijective F := by
    constructor
    · intro x y h
      exact (hs' x).symm.trans (((hbij _ _).mpr h).trans (hs' y))
    intro z
    obtain ⟨p,rfl⟩ := hsurj z
    exact ⟨sector p,hF p⟩
  let e := Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective F hbij') hcont
  refine ⟨(diskFanHomeomorph g).trans e,?_,?_⟩
  · intro i t
    have h1 : edge i t = sector (i,t,1) := by
      apply Subtype.ext
      change tri i (1-t.val) t.val = tri i (1*(1-t.val)) (1*t.val)
      rw [one_mul,one_mul]
    change F (diskFanHomeomorph g (sidePoint i t).val) = a i t
    rw [diskSide_edge,h1,hF]
    exact Subtype.ext (one_smul ℝ (a i t).val)
  intro x
  suffices h : ∀ y : Fan g, ‖(F y).val‖ = 1 - y.val none from
    h (diskFanHomeomorph g x)
  intro y
  obtain ⟨⟨i,t,r⟩,rfl⟩ := hs y
  rw [hF,sector_radius,sub_sub_cancel]
  exact hnorm i t r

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
theorem existsPolygonRadialDisk (g : ℕ) :
    ∃ (a : Side g → I → RoundDisk) (e : NzLean.HolomorphicConnections.PolygonFace.Disk g ≃ₜ RoundDisk),
      (∀ i, Continuous (a i)) ∧ (∀ i, Function.Injective (a i)) ∧
      (∀ i t, (a i t).val ∈ sphere (0:ℂ) 1) ∧
      (∀ z : RoundDisk, z.val ∈ sphere (0:ℂ) 1 → ∃ i t, a i t = z) ∧
      (∀ i j (s t : I), s.val ∈ Ioo (0:ℝ) 1 → a i s = a j t → i = j) ∧
      (∀ i j, a i 0 = a j 0 → i = j) ∧ (∀ i, a i 1 = a (nextSide i) 0) ∧
      (∀ i, Ascending (fun t => (a i t).val)) ∧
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
  obtain ⟨a,ha,hθ⟩ := regularFrame_ascending hn (by omega)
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
  exact ⟨a,e,hc,hi,hb,hcov,hs,ht,hj,fun i => hθ i (hm i),he⟩

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
