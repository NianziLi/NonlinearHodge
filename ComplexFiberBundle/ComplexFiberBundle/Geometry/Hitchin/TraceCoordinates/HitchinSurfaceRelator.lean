import ComplexFiberBundle.Geometry.WeilCriterion.WeilSurface
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The linearized surface relation -/

noncomputable section

open scoped BigOperators

namespace NonlinearHodge.PaperGeometry.Weil

variable {G : Type*} [Group G]

/-- A surface representation is determined by its handle generators,
and every tuple satisfying the relator determines a representation. -/
def surfaceRepresentationEquiv (g : ℕ) :
    (SurfaceGroup g →* G) ≃
      {u : Fin g × Bool → G // handleWord u (List.finRange g) = 1} where
  toFun ρ := ⟨fun j => ρ (PresentedGroup.of j), representation_relation ρ⟩
  invFun u := PresentedGroup.toGroup (fun r hr => by
    obtain rfl := Set.mem_singleton_iff.mp hr
    unfold surfaceRelator
    rw [map_handleWord]
    have eq : FreeGroup.lift u.val ∘ FreeGroup.of = u.val := funext fun _ => FreeGroup.lift_apply_of
    rw [eq]
    exact u.property)
  left_inv ρ := PresentedGroup.ext fun j => PresentedGroup.toGroup.of _
  right_inv u := Subtype.ext (funext fun j => PresentedGroup.toGroup.of _)

/-- The defining relation is equivalent to existence and uniqueness
of a representation with those generator values. -/
theorem handleWord_eq_one_iff_existsUnique_representation {g : ℕ} (u : Fin g × Bool → G) :
    handleWord u (List.finRange g) = 1 ↔
      ∃! ρ : SurfaceGroup g →* G, ∀ j, ρ (PresentedGroup.of j) = u j := by
  constructor
  · intro rel
    exact ⟨(surfaceRepresentationEquiv g).symm ⟨u,rel⟩,
      congrFun (congrArg Subtype.val ((surfaceRepresentationEquiv g).apply_symm_apply ⟨u,rel⟩)),
      fun ρ h => (surfaceRepresentationEquiv g).injective
        ((Subtype.ext (funext h)).trans ((surfaceRepresentationEquiv g).apply_symm_apply ⟨u,rel⟩).symm)⟩
  · rintro ⟨ρ,h,_⟩
    rw [← funext h]
    exact representation_relation ρ

end NonlinearHodge.PaperGeometry.Weil

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

variable {K L G ι : Type*} [Field K] [AddCommGroup L] [Module K L] [Group G]

/-- The commutator in the order used by the oriented surface presentation. -/
def commWord (a b : G) : G := a * b * a⁻¹ * b⁻¹

/-- The right-trivialized differential of the commutator of a handle. -/
def handleDerivative (ad : G →* (L ≃ₗ[K] L)) (a b : G) : L × L →ₗ[K] L :=
  (LinearMap.id - (ad (a * b * a⁻¹)).toLinearMap).coprod
    ((ad a).toLinearMap - (ad (commWord a b)).toLinearMap)

/-- The right-trivialized differential of a product of handle commutators. -/
def relatorDerivative (ad : G →* (L ≃ₗ[K] L)) (u : ι × Bool → G) :
    List ι → ((ι × Bool → L) →ₗ[K] L)
  | [] => 0
  | i :: tail =>
    let a := u (i,false)
    let b := u (i,true)
    (handleDerivative ad a b).comp ((LinearMap.proj (i,false)).prod (LinearMap.proj (i,true))) +
      (ad (commWord a b)).toLinearMap.comp (relatorDerivative ad u tail)

@[simp] theorem run_handleDerivative (ad : G →* (L ≃ₗ[K] L)) (a b : G) (x y : L) :
    handleDerivative ad a b (x,y) = x - ad (a * b * a⁻¹) x +
      (ad a y - ad (commWord a b) y) := rfl

@[simp] theorem relatorDerivative_cons (ad : G →* (L ≃ₗ[K] L)) (u : ι × Bool → G)
    (i : ι) (l : List ι) (v : ι × Bool → L) :
    relatorDerivative ad u (i :: l) v =
      handleDerivative ad (u (i,false)) (u (i,true)) (v (i,false), v (i,true)) +
        ad (commWord (u (i,false)) (u (i,true))) (relatorDerivative ad u l v) := rfl

private theorem relatorDerivative_congr (ad : G →* (L ≃ₗ[K] L)) (u : ι × Bool → G)
    (l : List ι) {v w : ι × Bool → L} (same : ∀ i ∈ l, ∀ j, v (i,j) = w (i,j)) :
    relatorDerivative ad u l v = relatorDerivative ad u l w := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [relatorDerivative_cons, relatorDerivative_cons, same i (by simp) false,
      same i (by simp) true, ih (fun j hj => same j (List.mem_cons_of_mem i hj))]

private def dualStabilizer (ad : G →* (L ≃ₗ[K] L)) (φ : Module.Dual K L) : Subgroup G where
  carrier := {g | ∀ x, φ (ad g x) = φ x}
  one_mem' := by intro x; simp
  mul_mem' := by
    intro a b ha hb x
    rw [map_mul, LinearEquiv.mul_apply, ha, hb]
  inv_mem' := by
    intro a ha x
    have h := ha (ad a⁻¹ x)
    rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one] at h
    exact h.symm

private theorem handleDerivative_annihilator (ad : G →* (L ≃ₗ[K] L))
    (φ : Module.Dual K L) (a b : G) :
    (∀ x y, φ (handleDerivative ad a b (x,y)) = 0) ↔
      a ∈ dualStabilizer ad φ ∧ b ∈ dualStabilizer ad φ := by
  let D := a * b * a⁻¹
  let C := commWord a b
  let H := dualStabilizer ad φ
  change _ ↔ a ∈ H ∧ b ∈ H
  constructor
  · intro h
    have hd : D ∈ H := by
      intro x
      have hx : φ x - φ (ad D x) = 0 := by simpa [D] using h x 0
      exact (sub_eq_zero.mp hx).symm
    have hc (y : L) : φ (ad a y) = φ (ad C y) := by
      have hy : φ (ad a y) - φ (ad C y) = 0 := by simpa [C] using h 0 y
      exact sub_eq_zero.mp hy
    have hab : a * b ∈ H := by
      intro x
      change φ (ad (a*b) x) = φ x
      rw [map_mul, LinearEquiv.mul_apply, hc, ← LinearEquiv.mul_apply, ← map_mul]
      exact (show C * b = D from by simp [C, D, commWord, mul_assoc]) ▸ hd x
    have ha : a ∈ H := by
      have hEq : D⁻¹ * (a*b) = a := by dsimp [D]; group
      exact hEq ▸ H.mul_mem (H.inv_mem hd) hab
    have hb : b ∈ H := by
      have hEq : a⁻¹ * (a*b) = b := by group
      exact hEq ▸ H.mul_mem (H.inv_mem ha) hab
    exact ⟨ha,hb⟩
  · rintro ⟨ha,hb⟩ x y
    have hd : D ∈ H := H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha)
    have hc : C ∈ H := H.mul_mem hd (H.inv_mem hb)
    change φ (x - ad D x + (ad a y - ad C y)) = 0
    rw [map_add, map_sub, map_sub, hd, hc, ha, sub_self, sub_self, add_zero]

/-- The annihilator of the surface differential consists exactly of
the covectors fixed by every handle generator. -/
theorem relatorDerivative_annihilator (ad : G →* (L ≃ₗ[K] L))
    (u : ι × Bool → G) (l : List ι) (nodup : l.Nodup) (φ : Module.Dual K L) :
    (∀ v, φ (relatorDerivative ad u l v) = 0) ↔
      (∀ i ∈ l, ∀ j, ∀ x, φ (ad (u (i,j)) x) = φ x) := by
  classical
  induction l with
  | nil => simp [relatorDerivative]
  | cons i l ih =>
    have hi := (List.nodup_cons.mp nodup).1
    have htail := (List.nodup_cons.mp nodup).2
    let H := dualStabilizer ad φ
    let a := u (i,false)
    let b := u (i,true)
    constructor
    · intro vanishes
      have head (x y : L) : φ (handleDerivative ad a b (x,y)) = 0 := by
        let v (k : ι × Bool) := if k.1 = i then (if k.2 then y else x) else 0
        have hv : relatorDerivative ad u l v = 0 := by
          rw [relatorDerivative_congr ad u l (w := 0)
            (fun j hj t => by
              have hji : j ≠ i := fun e => hi (e ▸ hj)
              simp [v, hji]),
            map_zero]
        simpa [v, hv, a, b] using vanishes v
      obtain ⟨ha,hb⟩ := (handleDerivative_annihilator ad φ a b).mp head
      have hc : commWord a b ∈ H :=
        H.mul_mem (H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha)) (H.inv_mem hb)
      have later (v : ι × Bool → L) : φ (relatorDerivative ad u l v) = 0 := by
        let v' (j : ι × Bool) := if j.1 = i then 0 else v j
        have eq : relatorDerivative ad u l v' = relatorDerivative ad u l v :=
          relatorDerivative_congr ad u l (fun j hj t => by
            have hji : j ≠ i := fun e => hi (e ▸ hj)
            simp [v', hji])
        have h := vanishes v'
        rw [relatorDerivative_cons, eq] at h
        change φ (handleDerivative ad a b (v' (i,false),v' (i,true)) +
          ad (commWord a b) (relatorDerivative ad u l v)) = 0 at h
        have fixed (x : L) : φ (ad (commWord a b) x) = φ x := hc x
        simpa [v', map_add, fixed] using h
      intro j hj t
      rcases List.mem_cons.mp hj with rfl | hj
      · cases t
        · exact ha
        · exact hb
      · exact (ih htail).mp later j hj t
    · intro fixed v
      have ha : a ∈ H := fixed i (by simp) false
      have hb : b ∈ H := fixed i (by simp) true
      have hc : commWord a b ∈ H :=
        H.mul_mem (H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha)) (H.inv_mem hb)
      have head := (handleDerivative_annihilator ad φ a b).mpr ⟨ha,hb⟩
        (v (i,false)) (v (i,true))
      have tail := (ih htail).mpr (fun j hj => fixed j (List.mem_cons_of_mem i hj)) v
      rw [relatorDerivative_cons]
      change φ (handleDerivative ad a b (v (i,false),v (i,true)) +
        ad (commWord a b) (relatorDerivative ad u l v)) = 0
      rw [map_add, head, hc, tail, add_zero]

/-- Infinitesimal simultaneous conjugation changes the relator by
conjugation of its value. At a representation that value is the identity. -/
theorem relatorDerivative_conjugation (ad : G →* (L ≃ₗ[K] L))
    (u : ι × Bool → G) (l : List ι) (q : L) :
    relatorDerivative ad u l (fun j => q - ad (u j) q) =
      q - ad (Weil.handleWord u l) q := by
  have handle (a b : G) :
      handleDerivative ad a b (q - ad a q, q - ad b q) = q - ad (commWord a b) q := by
    have da : (a * b * a⁻¹) * a = a * b := by group
    have cb : commWord a b * b = a * b * a⁻¹ := by unfold commWord; group
    simp only [run_handleDerivative, map_sub, ← LinearEquiv.mul_apply, ← map_mul]
    rw [da, cb]
    abel
  induction l with
  | nil => simp [relatorDerivative, Weil.handleWord, Weil.liftedSurfaceWord]
  | cons i l ih =>
    rw [relatorDerivative_cons, handle, ih]
    change _ = q - ad (commWord (u (i,false)) (u (i,true)) * Weil.handleWord u l) q
    rw [map_mul, LinearEquiv.mul_apply, map_sub]
    abel

/-- Goldman’s surjectivity criterion from a nondegenerate invariant
pairing and a vanishing infinitesimal centralizer. -/
theorem surjective_relatorDerivative (ad : G →* (L ≃ₗ[K] L))
    (u : ι × Bool → G) (l : List ι) (nodup : l.Nodup)
    (pairing : L ≃ₗ[K] Module.Dual K L)
    (invariant : ∀ g x y, pairing (ad g x) (ad g y) = pairing x y)
    (centralizer : ∀ q, (∀ i ∈ l, ∀ j, ad (u (i,j)) q = q) → q = 0) :
    Function.Surjective (relatorDerivative ad u l) := by
  let D := relatorDerivative ad u l
  apply LinearMap.range_eq_top.mp
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  apply le_antisymm _ bot_le
  intro φ hφ
  have vanishes (v : ι × Bool → L) : φ (D v) = 0 :=
    ((LinearMap.range D).mem_dualAnnihilator φ).1 hφ (D v) ⟨v,rfl⟩
  have fixed := (relatorDerivative_annihilator ad u l nodup φ).1 vanishes
  obtain ⟨q,hq⟩ := pairing.surjective φ
  have zero : q = 0 := by
    apply centralizer
    intro i hi j
    let g := u (i,j)
    apply pairing.injective
    ext x
    have hx := (ad g).apply_symm_apply x
    calc
      pairing (ad g q) x = pairing (ad g q) (ad g ((ad g).symm x)) := by rw [hx]
      _ = pairing q ((ad g).symm x) := invariant g q _
      _ = pairing q x := by
        rw [hq, ← fixed i hi j ((ad g).symm x), hx]
  rw [zero,map_zero] at hq
  rw [← hq]
  exact Submodule.zero_mem _

/-- For the chosen presentation of a surface group, the generator
tuple satisfies the relation and its linearization is onto under the
infinitesimal-centralizer condition. -/
theorem surfaceRepresentation_relator_regular {g : ℕ}
    (ρ : Weil.SurfaceGroup g →* G) (ad : G →* (L ≃ₗ[K] L))
    (pairing : L ≃ₗ[K] Module.Dual K L)
    (invariant : ∀ a x y, pairing (ad a x) (ad a y) = pairing x y)
    (centralizer : ∀ q, (∀ j, ad (ρ (PresentedGroup.of j)) q = q) → q = 0) :
    let u := fun j => ρ (PresentedGroup.of j)
    Weil.handleWord u (List.finRange g) = 1 ∧
      Function.Surjective (relatorDerivative ad u (List.finRange g)) := by
  refine ⟨Weil.representation_relation ρ,
    surjective_relatorDerivative ad _ _ (List.nodup_finRange g) pairing invariant ?_⟩
  intro q h
  exact centralizer q (fun j => h j.1 (List.mem_finRange _) j.2)

end NonlinearHodge.PaperGeometry.RelativeHolonomy