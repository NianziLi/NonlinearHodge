import ComplexFiberBundle.Geometry.PeriodMaps.CurveArcsCode
namespace ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

noncomputable section

open scoped Topology
open Filter

universe u v w
variable {X : Type u} [TopologicalSpace X]
variable {m : ℕ}


namespace OverlapAtlas

variable {A : Type v} [AddCommGroup A]
variable (D : OverlapAtlas X m A)

def touches (e : D.Edge) (p : Junction D.K) : Prop :=
  ∃ i j, i < j ∧ p.val ∈ D.K i ∩ D.K j ∧ D.code i j p.val = e

/-- A label without junctions is assigned two dummy endpoints. Otherwise
the positively oriented endpoint is determined by the crossing sign. -/
def endRule (e : D.Edge) (a b : Option (Junction D.K)) : Prop :=
  (a = none ↔ b = none) ∧
  (∀ p, (a = some p ∨ b = some p) → D.touches e p) ∧
  ∀ (p : Junction D.K) (i j : Fin m), i < j → p.val ∈ D.K i ∩ D.K j →
    D.code i j p.val = e → ∀ τ : ℝ, (τ = 1 ∨ τ = -1) → D.Ends i j p.val τ →
    ((flag (some p) a - flag (some p) b : ℤ) : ℝ) = τ

theorem define_ends (e : D.Edge) : ∃ a b, D.endRule e a b := by
  classical
  by_cases h : ∃ p, D.touches e p
  · obtain ⟨p,i,j,hij,hp,rfl⟩ := h
    let B := D.pair i j p hij hp
    have hq : D.code i j B.q.val = D.code i j p.val := D.code_pair hij hp
    have hp' : D.touches (D.code i j p.val) p := ⟨i,j,hij,hp,rfl⟩
    have hq' : D.touches (D.code i j p.val) B.q :=
      ⟨i,j,hij,B.sub B.right,hq⟩
    have pair (z : Junction D.K) (k l : Fin m)
        (he : D.code k l z.val = D.code i j p.val)
        (τ : ℝ) (ht : τ = 1 ∨ τ = -1) (he' : D.Ends k l z.val τ) :
        (z = p ∧ τ = B.sign) ∨ (z = B.q ∧ τ = -B.sign) := by
      have hk : k = i := congrArg Prod.fst he
      have hl : l = j := congrArg (fun e : D.Edge => e.2.1) he
      subst k l
      have hz : z.val ∈ B.B := D.code_detects hij hp _ he
      rcases B.orient _ hz τ ht he' with ⟨hz',h'⟩ | ⟨hz',h'⟩
      · exact .inl ⟨Subtype.ext hz',h'⟩
      · exact .inr ⟨Subtype.ext hz',h'⟩
    have hx : (some B.q : Option (Junction D.K)) ≠ some p :=
      fun h => B.distinct (Option.some.inj h)
    rcases B.sign_unit with hb | hb
    · refine ⟨some p,some B.q,by simp,?_,?_⟩
      · intro z hz
        rcases hz with hz | hz
        · exact (Option.some.inj hz) ▸ hp'
        · exact (Option.some.inj hz) ▸ hq'
      · intro z k l _ _ he τ ht ht'
        rcases pair z k l he τ ht ht' with ⟨rfl,hτ⟩ | ⟨hz,hτ⟩
        · rw [hτ,hb,flag_same,flag_miss hx]
          norm_num
        · rw [hz,hτ,hb,flag_same,flag_miss hx.symm]
          norm_num
    · refine ⟨some B.q,some p,by simp,?_,?_⟩
      · intro z hz
        rcases hz with hz | hz
        · exact (Option.some.inj hz) ▸ hq'
        · exact (Option.some.inj hz) ▸ hp'
      · intro z k l _ _ he τ ht ht'
        rcases pair z k l he τ ht ht' with ⟨rfl,hτ⟩ | ⟨hz,hτ⟩
        · rw [hτ,hb,flag_same,flag_miss hx]
          norm_num
        · rw [hz,hτ,hb,flag_same,flag_miss hx.symm]
          norm_num
  · refine ⟨none,none,Iff.rfl,by simp,?_⟩
    intro p i j hij hp he
    exact (h ⟨p,i,j,hij,hp,he⟩).elim

theorem touched_at_triple (p : Junction D.K)
    (i j k : Fin m) (hij : i < j) (hjk : j < k)
    (hi : p.val ∈ D.K i) (hj : p.val ∈ D.K j) (hk : p.val ∈ D.K k)
    (e : D.Edge) (he : D.touches e p) :
    e = D.code i j p.val ∨ e = D.code j k p.val ∨ e = D.code i k p.val := by
  obtain ⟨a,b,hab,h,rfl⟩ := he
  have ho := D.only p i j k hij hjk hi hj hk
  rcases ho a h.1 with rfl | rfl | rfl <;> rcases ho b h.2 with rfl | rfl | rfl <;>
    first | omega | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)

/-- Each vertex column is the oriented triangle of the three incident
regions, up to the common orientation of that triangle. -/
theorem vertex_column (a b : D.Edge → Option (Junction D.K))
    (hr : ∀ e, D.endRule e (a e) (b e))
    (p : Junction D.K) (i j k : Fin m) (hij : i < j) (hjk : j < k)
    (hi : p.val ∈ D.K i) (hj : p.val ∈ D.K j) (hk : p.val ∈ D.K k) :
    let v := flag (D.code i j p.val) + flag (D.code j k p.val) - flag (D.code i k p.val)
    let u := faceIncidence a b (flag (some p))
    u = v ∨ u = -v := by
  let v := flag (D.code i j p.val) + flag (D.code j k p.val) - flag (D.code i k p.val)
  let u := faceIncidence a b (flag (some p))
  obtain ⟨σ,hs,h₁,h₂,h₃⟩ := D.triple p i j k hij hjk hi hj hk
  have hs' : -σ = 1 ∨ -σ = -1 := by rcases hs with h | h <;> simp [h]
  have h12 : D.code i j p.val ≠ D.code j k p.val := fun h =>
    hij.ne (congrArg Prod.fst h)
  have h13 : D.code i j p.val ≠ D.code i k p.val := fun h =>
    hjk.ne (congrArg (fun e : D.Edge => e.2.1) h)
  have h23 : D.code j k p.val ≠ D.code i k p.val := fun h =>
    hij.ne (congrArg Prod.fst h.symm)
  have he (e : D.Edge) : (u e : ℝ) = σ * (v e : ℝ) := by
    by_cases ht : D.touches e p
    · rcases D.touched_at_triple p i j k hij hjk hi hj hk e ht with rfl | rfl | rfl
      · have ha : (u (D.code i j p.val) : ℝ) = σ :=
          (hr _).2.2 p i j hij ⟨hi,hj⟩ rfl σ hs h₁
        simp [ha,v,flag_miss h12,flag_miss h13]
      · have ha : (u (D.code j k p.val) : ℝ) = σ :=
          (hr _).2.2 p j k hjk ⟨hj,hk⟩ rfl σ hs h₃
        simp [ha,v,flag_miss h12.symm,flag_miss h23]
      · have ha : (u (D.code i k p.val) : ℝ) = -σ :=
          (hr _).2.2 p i k (hij.trans hjk) ⟨hi,hk⟩ rfl (-σ) hs' h₂
        simp [ha,v,flag_miss h13.symm,flag_miss h23.symm]
    · have ha : a e ≠ some p := fun h => ht ((hr e).2.1 p (.inl h))
      have hb : b e ≠ some p := fun h => ht ((hr e).2.1 p (.inr h))
      have hu : u e = 0 := by
        change flag (some p) (a e) - flag (some p) (b e) = 0
        rw [flag_miss ha,flag_miss hb,sub_zero]
      have h1 : e ≠ D.code i j p.val := fun h => ht ⟨i,j,hij,⟨hi,hj⟩,h.symm⟩
      have h2 : e ≠ D.code j k p.val := fun h => ht ⟨j,k,hjk,⟨hj,hk⟩,h.symm⟩
      have h3 : e ≠ D.code i k p.val := fun h => ht ⟨i,k,hij.trans hjk,⟨hi,hk⟩,h.symm⟩
      simp [hu,v,flag_miss h1,flag_miss h2,flag_miss h3]
  change u = v ∨ u = -v
  rcases hs with hs | hs
  · left
    funext e
    have he' := he e
    rw [hs,one_mul] at he'
    exact_mod_cast he'
  · right
    funext e
    have he' := he e
    rw [hs,neg_one_mul] at he'
    rw [Pi.neg_apply]
    exact_mod_cast he'

theorem edge_incidence :
    ∃ a b : D.Edge → Option (Junction D.K),
      transitionRelations D.K (orientedVector D.code) = (faceIncidence a b).range := by
  choose a b hr using D.define_ends
  exact ⟨a,b,junction_incidence D.K D.finite D.code a b (fun e => (hr e).1)
    (D.vertex_column a b hr)⟩
end OverlapAtlas

end

end ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
