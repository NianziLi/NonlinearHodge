import ComplexFiberBundle.Topology.Surfaces.CompactSurfaceMarkedPolygon

noncomputable section
open Set Metric Filter
open NzLean.HolomorphicConnections.PolygonFace
open ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
open scoped unitInterval ComplexConjugate

namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/-- Reflection of the closed unit disk in the real axis. -/
def reflectDisk (z : RoundDisk) : RoundDisk :=
  ⟨star z.val,by
    rw [mem_closedBall_zero_iff,norm_star]
    exact mem_closedBall_zero_iff.mp z.property⟩

theorem continuous_reflectDisk : Continuous reflectDisk :=
  continuous_subtype_val.star.subtype_mk _

theorem reflectDisk_involutive : Function.Involutive reflectDisk :=
  fun z => Subtype.ext (star_star z.val)

private lemma mirror_circle (z : RoundDisk) :
    (reflectDisk z).val ∈ sphere (0:ℂ) 1 ↔ z.val ∈ sphere (0:ℂ) 1 := by
  change star z.val ∈ sphere (0:ℂ) 1 ↔ _
  rw [mem_sphere_zero_iff_norm,mem_sphere_zero_iff_norm,norm_star]

private lemma mirror_angle (x : ℝ) : (Circle.exp (-x) : ℂ) = star (Circle.exp x : ℂ) := by
  rw [Circle.coe_exp,Circle.coe_exp]
  change _ = conj (Complex.exp _)
  rw [← Complex.exp_conj]
  simp

variable {g : ℕ}

private def mirrorBlock (b : Block g) : Block g :=
  ⟨max g 1 - 1 - b.val,by omega⟩

private lemma mirrorBlock_twice (b : Block g) : mirrorBlock (mirrorBlock b) = b := by
  apply Fin.ext
  have hb : b.val < max g 1 := b.isLt
  simp only [mirrorBlock]
  omega

private lemma mirrorBlock_step (b : Block g) :
    advance (mirrorBlock (advance b)) = mirrorBlock b := by
  apply Fin.ext
  have hb : b.val < max g 1 := b.isLt
  simp only [advance,mirrorBlock]
  split_ifs <;> omega

private def mirrorSide (i : Side g) : Side g := (mirrorBlock i.1,i.2.rev)

private lemma mirrorSide_twice : Function.Involutive (mirrorSide (g:=g)) := by
  rintro ⟨b,k⟩
  simp only [mirrorSide,mirrorBlock_twice,Fin.rev_rev]

private lemma mirror_four : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide

private lemma mirrorSide_pair (i : Side g) :
    mirrorSide (pairedSide i) = pairedSide (mirrorSide i) := by
  rcases i with ⟨b,k⟩
  rcases mirror_four k with rfl|rfl|rfl|rfl <;> rfl

private lemma mirrorSide_next (i : Side g) :
    nextSide (mirrorSide (nextSide i)) = mirrorSide i := by
  rcases i with ⟨b,k⟩
  rcases mirror_four k with rfl|rfl|rfl|rfl
  · rfl
  · rfl
  · rfl
  · change (advance (mirrorBlock (advance b)),(0:Fin 4)) = (mirrorBlock b,0)
    rw [mirrorBlock_step]

private lemma mirror_next_injective : Function.Injective (nextSide (g:=g)) := by
  intro i j h
  apply mirrorSide_twice.injective
  rw [← mirrorSide_next i,← mirrorSide_next j,h]

/-- Reflect the disk and reverse the block order, the four positions in
each block, and the side parameters. Paired sides still correspond,
while the new angular lifts are again strictly increasing. -/
theorem mirrorFrame {g : ℕ} {a : Side g → I → RoundDisk}
    (ha : Frame (polygonWord g) a) (hj : ∀ i, a i 1 = a (nextSide i) 0)
    (hθ : ∀ i, Ascending (fun t => (a i t).val)) :
    ∃ (m : Side g → Side g) (b : Side g → I → RoundDisk), Function.Involutive m ∧
      (∀ i, m (pairedSide i) = pairedSide (m i)) ∧ Frame (polygonWord g) b ∧
      (∀ i, b i 1 = b (nextSide i) 0) ∧
      (∀ i, Ascending (fun t => (b i t).val)) ∧
      ∀ i t, reflectDisk (b i t) = a (m i) (σ t) := by
  let b := fun (i : Side g) (t : I) => reflectDisk (a (mirrorSide i) (σ t))
  have hc (i) : b i 1 = b (nextSide i) 0 := by
    simp only [b,unitInterval.symm_one,unitInterval.symm_zero,hj,mirrorSide_next]
  refine ⟨mirrorSide,b,mirrorSide_twice,mirrorSide_pair,?_,hc,?_,
    fun _ _ => reflectDisk_involutive _⟩
  · refine ⟨fun i _ => continuous_reflectDisk.comp
      ((ha.continuous _ (mem_polygonWord (mirrorSide i))).comp unitInterval.continuous_symm),
      fun i _ => reflectDisk_involutive.injective.comp
        ((ha.injective _ (mem_polygonWord (mirrorSide i))).comp unitInterval.symm_involutive.injective),
      fun i _ t => (mirror_circle _).mpr (ha.on_circle _ (mem_polygonWord (mirrorSide i)) (σ t)),
      ?_,?_,?_,polygonWord_closes b hc⟩
    · intro z hz
      obtain ⟨i,_,t,ht⟩ := ha.cover (reflectDisk z) ((mirror_circle _).mpr hz)
      refine ⟨mirrorSide i,mem_polygonWord _,σ t,?_⟩
      simp only [b,mirrorSide_twice i,unitInterval.symm_symm,ht,reflectDisk_involutive z]
    · intro i _ j _ s t hs h
      exact mirrorSide_twice.injective (ha.separate _ (mem_polygonWord (mirrorSide i))
        _ (mem_polygonWord (mirrorSide j)) (σ s) (σ t) (turn_inside true hs)
        (reflectDisk_involutive.injective h))
    · intro i _ j _ h
      have he : a (mirrorSide i) (σ 0) = a (mirrorSide j) (σ 0) :=
        reflectDisk_involutive.injective h
      rw [unitInterval.symm_zero,hj,hj] at he
      exact mirrorSide_twice.injective
        (mirror_next_injective (ha.starts _ (mem_polygonWord _) _ (mem_polygonWord _) he))
  · intro i
    obtain ⟨θ,hcont,hmono,he⟩ := hθ (mirrorSide i)
    exact ⟨fun t => -θ (σ t),(hcont.comp unitInterval.continuous_symm).neg,
      fun _ _ h => neg_lt_neg (hmono (unitInterval.strictAnti_symm h)),
      fun t => (mirror_angle _).trans (congrArg star (he (σ t)))⟩

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
