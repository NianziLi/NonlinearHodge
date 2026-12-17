import ComplexFiberBundle.Geometry.HodgeVariation.PeriodExtension

/-!
# Integral multiplicity of the surface relator

A change of surface presentation lifts to a substitution on words. The
relator is sent to a product of conjugates of the new relator and its
inverse. Evaluation in the Heisenberg group gives one integer multiple
of the alternating sum, independent of the two periods being tested.
-/
noncomputable section
open NzLean.HolomorphicConnections.PolygonEdgePresentation
namespace ComplexFiberBundle.Geometry.PeriodMaps.CupPairing
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {Γ : Type*} [Group Γ] {g : ℕ}
    (M : (FreeGroup (Letter g) ⧸ normalRelator g) ≃* Γ)

private def markedQuotient : FreeGroup (Letter g) →* Γ :=
  M.toMonoidHom.comp (QuotientGroup.mk' (normalRelator g))

private theorem marked_kernel (w : FreeGroup (Letter g)) :
    markedQuotient M w = 1 ↔ w ∈ normalRelator g := by
  change M (QuotientGroup.mk' (normalRelator g) w) = 1 ↔ _
  rw [map_eq_one_iff M M.injective]
  change w ∈ (QuotientGroup.mk' _).ker ↔ _
  rw [QuotientGroup.ker_mk']

private def periodLift (p q : Γ → ℂ) : FreeGroup (Letter g) →* Heis :=
  FreeGroup.lift (fun i : Letter g => Heis.mk (p (edgeGen M i)) (q (edgeGen M i)) 0)

private theorem lift_letter (p q : Γ → ℂ) (i : Letter g) :
    periodLift M p q (FreeGroup.of i) = ⟨p (edgeGen M i), q (edgeGen M i), 0⟩ := by
  simp [periodLift]

private theorem lift_horizontal (p q : Γ → ℂ)
    (hp : ∀ a b, p (a*b) = p a + p b) (hq : ∀ a b, q (a*b) = q a + q b)
    (w : FreeGroup (Letter g)) :
    (periodLift M p q w).x = p (markedQuotient M w) ∧
    (periodLift M p q w).y = q (markedQuotient M w) := by
  induction w using FreeGroup.induction_on with
  | one =>
    have h₁ := hp 1 1
    have h₂ := hq 1 1
    rw [one_mul] at h₁ h₂
    rw [map_one,map_one]
    exact ⟨(left_eq_add.mp h₁).symm,(left_eq_add.mp h₂).symm⟩
  | of i =>
    rw [lift_letter]
    exact ⟨rfl,rfl⟩
  | inv_of i =>
    have hinv (r : Γ → ℂ) (hr : ∀ a b, r (a*b) = r a + r b) (x : Γ) :
        -r x = r x⁻¹ := by
      have ho := hr 1 1
      rw [one_mul] at ho
      exact neg_eq_of_add_eq_zero_right ((hr _ _).symm.trans (by rw [mul_inv_cancel,left_eq_add.mp ho]))
    rw [map_inv,map_inv,lift_letter]
    exact ⟨hinv p hp _,hinv q hq _⟩
  | mul a b ha hb =>
    rw [map_mul,map_mul,hp,hq]
    exact ⟨congrArg₂ (· + ·) ha.1 hb.1,congrArg₂ (· + ·) ha.2 hb.2⟩

private theorem central_conj (x : Heis) (z : ℂ) :
    x * ⟨0,0,z⟩ * x⁻¹ = ⟨0,0,z⟩ := by
  have h : x * Heis.mk 0 0 z = Heis.mk 0 0 z * x := by
    apply Heis.ext
    · exact add_comm _ _
    · exact add_comm _ _
    · change x.z + z + x.x * 0 = z + x.z + 0 * x.y
      ring
  rw [h,mul_inv_cancel_right]

private def coefficientWords : Subgroup (FreeGroup (Letter g)) where
  carrier := {w | ∃ n : ℤ, ∀ p q, periodLift M p q w = ⟨0,0,(n : ℂ) * S M p q⟩}
  one_mem' := by
    refine ⟨0,?_⟩
    intro p q
    rw [map_one,Int.cast_zero,zero_mul]
    rfl
  mul_mem' := by
    rintro x y ⟨m,hm⟩ ⟨n,hn⟩
    refine ⟨m+n,?_⟩
    intro p q
    rw [map_mul,hm,hn,Int.cast_add,add_mul]
    apply Heis.ext
    · exact zero_add _
    · exact zero_add _
    · exact (congrArg (fun z : ℂ => _ + z) (zero_mul (0:ℂ))).trans (add_zero _)
  inv_mem' := by
    rintro x ⟨m,hm⟩
    refine ⟨-m,?_⟩
    intro p q
    rw [map_inv,hm,Int.cast_neg,neg_mul]
    apply Heis.ext
    · exact neg_zero
    · exact neg_zero
    · exact (congrArg (fun z : ℂ => _ + z) (zero_mul (0:ℂ))).trans (add_zero _)

private theorem relator_coefficients : normalRelator g ≤ coefficientWords M := by
  let _ : (coefficientWords M).Normal := by
    constructor
    rintro x ⟨m,hm⟩ y
    refine ⟨m,?_⟩
    intro p q
    rw [map_mul,map_mul,map_inv,hm,central_conj]
  apply Subgroup.normalClosure_le_normal
  intro x hx
  rw [show x = relator g from hx]
  refine ⟨1,?_⟩
  intro p q
  rw [Int.cast_one,one_mul]
  exact Heis.relator_value M p q _ (fun i => congrArg Heis.x (lift_letter M p q i))
    (fun i => congrArg Heis.y (lift_letter M p q i))

variable {Λ : Type*} [Group Λ] {l : ℕ}
    (N : (FreeGroup (Letter l) ⧸ normalRelator l) ≃* Λ)

/-- The induced map on the alternating form is multiplication by an
integer that depends on the homomorphism and the markings alone. -/
theorem period_multiplicity (φ : Γ →* Λ) :
    ∃ n : ℤ, ∀ p q : Λ → ℂ, (∀ a b, p (a*b) = p a + p b) →
    (∀ a b, q (a*b) = q a + q b) → S M (p ∘ φ) (q ∘ φ) = (n : ℂ) * S N p q := by
  have onto : Function.Surjective (markedQuotient N) :=
    N.surjective.comp (QuotientGroup.mk'_surjective _)
  choose w hw using fun i : Letter g => onto (φ (edgeGen M i))
  let F := FreeGroup.lift w
  have h (i : Letter g) : markedQuotient N (F (FreeGroup.of i)) = φ (edgeGen M i) := by
    simpa [F] using hw i
  have he : (markedQuotient N).comp F = φ.comp (markedQuotient M) := by
    let e : (Letter g → Λ) ≃ (FreeGroup (Letter g) →* Λ) := FreeGroup.lift
    exact e.symm.injective (funext h)
  have hk : F (relator g) ∈ normalRelator l := by
    apply (marked_kernel N _).mp
    change ((markedQuotient N).comp F) (relator g) = _
    rw [he,MonoidHom.comp_apply,(marked_kernel M _).mpr
      (Subgroup.subset_normalClosure (Set.mem_singleton _)),map_one]
  obtain ⟨n,hn⟩ := relator_coefficients N hk
  refine ⟨n,?_⟩
  intro p q hp hq
  have e := Heis.relator_value M (p ∘ φ) (q ∘ φ) ((periodLift N p q).comp F)
    (fun i => (lift_horizontal N p q hp hq _).1.trans (congrArg p (h i)))
    (fun i => (lift_horizontal N p q hp hq _).2.trans (congrArg q (h i)))
  rw [MonoidHom.comp_apply,hn] at e
  exact congrArg Heis.z e.symm

end ComplexFiberBundle.Geometry.PeriodMaps.CupPairing
end
