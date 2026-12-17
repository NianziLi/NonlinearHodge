import ComplexFiberBundle.Geometry.PeriodMaps.PeriodQuotientTopology

/-! # The total quotient of a marked family of period lattices -/

noncomputable section
open Topology

namespace NonlinearHodge.PaperGeometry.PeriodCoordinates

variable {k : ℕ} {S : Type*} [TopologicalSpace S]

abbrev FamilyEnd (n : ℕ) := (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)

variable (X : S → FamilyEnd k) (Y : S → (FamilyEnd k)ˣ)

abbrev familyYlin (Y : S → (FamilyEnd k)ˣ) (s : S) : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) := (ContinuousLinearEquiv.ofUnit (Y s)).toLinearEquiv

/-- Change simultaneously to flat logarithmic coordinates at each parameter. -/
def familyPeriod (X : S → FamilyEnd k) (Y : S → (FamilyEnd k)ˣ) (x : S × Coordinates (Fin k → ℝ)) : S × Coordinates (Fin k → ℝ) :=
  (x.1, period (familyYlin Y x.1) (X x.1).toLinearMap x.2)

def familyOfPeriod (X : S → FamilyEnd k) (Y : S → (FamilyEnd k)ˣ) (z : S × Coordinates (Fin k → ℝ)) : S × Coordinates (Fin k → ℝ) :=
  (z.1, ofPeriod (familyYlin Y z.1) (X z.1).toLinearMap z.2)

def familyPeriodHomeomorph (hX : Continuous X) (hY : Continuous Y) :
    S × Coordinates (Fin k → ℝ) ≃ₜ S × Coordinates (Fin k → ℝ) where
  toFun := familyPeriod X Y
  invFun := familyOfPeriod X Y
  left_inv x := Prod.ext rfl (ofPeriod_period _ _ _)
  right_inv z := Prod.ext rfl (period_ofPeriod _ _ _)
  continuous_toFun := by
    have hi : Continuous (fun s : S => ((Y s)⁻¹ : (FamilyEnd k)ˣ).val) := Units.continuous_coe_inv.comp hY
    have hy : Continuous (fun s : S => (Y s).val) := Units.continuous_val.comp hY
    change Continuous (fun v : S × Coordinates (Fin k → ℝ) => (v.1,
      ((((Y v.1)⁻¹ : (FamilyEnd k)ˣ).val v.2.1.2, -v.2.2.1),
       (v.2.1.1 - X v.1 (((Y v.1)⁻¹ : (FamilyEnd k)ˣ).val v.2.1.2), X v.1 v.2.2.1 - (Y v.1).val v.2.2.2))))
    let qx := continuous_fst.comp (continuous_fst.comp (continuous_snd (X := S) (Y := Coordinates (Fin k → ℝ))))
    let qy := continuous_snd.comp (continuous_fst.comp (continuous_snd (X := S) (Y := Coordinates (Fin k → ℝ))))
    let px := continuous_fst.comp (continuous_snd.comp (continuous_snd (X := S) (Y := Coordinates (Fin k → ℝ))))
    let py := continuous_snd.comp (continuous_snd.comp (continuous_snd (X := S) (Y := Coordinates (Fin k → ℝ))))
    let x := hX.comp (continuous_fst (X := S) (Y := Coordinates (Fin k → ℝ)))
    let y := hy.comp (continuous_fst (X := S) (Y := Coordinates (Fin k → ℝ)))
    let j := hi.comp (continuous_fst (X := S) (Y := Coordinates (Fin k → ℝ)))
    exact continuous_fst.prodMk (((j.clm_apply qy).prodMk px.neg).prodMk
        ((qx.sub (x.clm_apply (j.clm_apply qy))).prodMk ((x.clm_apply px).sub (y.clm_apply py))))
  continuous_invFun := by
    have hi : Continuous (fun s : S => ((Y s)⁻¹ : (FamilyEnd k)ˣ).val) := Units.continuous_coe_inv.comp hY
    have hy : Continuous (fun s : S => (Y s).val) := Units.continuous_val.comp hY
    change Continuous (fun v : S × Coordinates (Fin k → ℝ) => (v.1,
      ((v.2.2.1 + X v.1 v.2.1.1, (Y v.1).val v.2.1.1),
       (-v.2.1.2, ((Y v.1)⁻¹ : (FamilyEnd k)ˣ).val (-(X v.1 v.2.1.2) - v.2.2.2)))))
    let qx := continuous_fst.comp (continuous_fst.comp (continuous_snd (X := S) (Y := Coordinates (Fin k → ℝ))))
    let qy := continuous_snd.comp (continuous_fst.comp (continuous_snd (X := S) (Y := Coordinates (Fin k → ℝ))))
    let px := continuous_fst.comp (continuous_snd.comp (continuous_snd (X := S) (Y := Coordinates (Fin k → ℝ))))
    let py := continuous_snd.comp (continuous_snd.comp (continuous_snd (X := S) (Y := Coordinates (Fin k → ℝ))))
    let x := hX.comp (continuous_fst (X := S) (Y := Coordinates (Fin k → ℝ)))
    let y := hy.comp (continuous_fst (X := S) (Y := Coordinates (Fin k → ℝ)))
    let j := hi.comp (continuous_fst (X := S) (Y := Coordinates (Fin k → ℝ)))
    exact continuous_fst.prodMk (((px.add (x.clm_apply qx)).prodMk (y.clm_apply qx)).prodMk
        (qy.neg.prodMk (j.clm_apply ((x.clm_apply qy).neg.sub py))))

/-- Exponentiated periods of the family of lattice quotients. -/
def familyPeriodUnits (X : S → FamilyEnd k) (Y : S → (FamilyEnd k)ˣ) (x : S × Coordinates (Fin k → ℝ)) : S × ((Fin k → ℂˣ) × (Fin k → ℂˣ)) :=
  (x.1, periodUnits (familyYlin Y x.1) (X x.1).toLinearMap x.2)

omit [TopologicalSpace S] in
theorem familyPeriodUnits_eq_iff (a b : S × Coordinates (Fin k → ℝ)) :
    familyPeriodUnits X Y a = familyPeriodUnits X Y b ↔ a.1 = b.1 ∧
    ∃ m n : Fin k → ℤ, a.2 = b.2 + latticeVector (familyYlin Y b.1) (X b.1).toLinearMap m n := by
  rcases a with ⟨s,v⟩
  rcases b with ⟨t,w⟩
  constructor
  · intro h
    have e : s = t := congrArg Prod.fst h
    subst t
    exact ⟨rfl, (periodUnits_eq_iff _ _ _ _).mp (congrArg Prod.snd h)⟩
  · rintro ⟨e, h⟩
    change s = t at e
    subst t
    exact Prod.ext rfl ((periodUnits_eq_iff _ _ _ _).mpr h)

omit [TopologicalSpace S] in
theorem familyPeriodUnits_surjective : Function.Surjective (familyPeriodUnits X Y) := by
  rintro ⟨s,z⟩
  obtain ⟨v,hv⟩ := periodUnits_surjective (familyYlin Y s) (X s).toLinearMap z
  exact ⟨(s,v), Prod.ext rfl hv⟩

private theorem periodUnits_ofPeriod (Y₀ Y₁ : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ))
    (X₀ X₁ : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)) (v : Coordinates (Fin k → ℝ)) :
    periodUnits Y₁ X₁ v = periodUnits Y₀ X₀ (ofPeriod Y₀ X₀ (period Y₁ X₁ v)) := by
  refine Prod.ext (funext fun i => Units.ext ?_) (funext fun i => Units.ext ?_)
  all_goals simp only [periodUnits, period_ofPeriod] <;> rfl

theorem familyPeriodUnits_quotientMap (hX : Continuous X) (hY : Continuous Y) :
    IsQuotientMap (familyPeriodUnits X Y) := by
  let X₀ : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) := 0
  let Y₀ := LinearEquiv.refl ℝ (Fin k → ℝ)
  let e := (familyPeriodHomeomorph X Y hX hY).trans
    ((Homeomorph.refl S).prodCongr (periodLinearEquiv Y₀ X₀).toContinuousLinearEquiv.toHomeomorph.symm)
  have eq : familyPeriodUnits X Y = Prod.map id (periodUnits Y₀ X₀) ∘ e := by
    funext a
    refine Prod.ext (by rfl) ?_
    change periodUnits (familyYlin Y a.1) (X a.1).toLinearMap a.2 =
      periodUnits Y₀ X₀ (ofPeriod Y₀ X₀ (period (familyYlin Y a.1) (X a.1).toLinearMap a.2))
    exact periodUnits_ofPeriod _ _ _ _ _
  rw [eq]
  exact ((IsOpenMap.id.prodMap (periodUnits_openMap Y₀ X₀)).comp e.isOpenMap).isQuotientMap
    ((continuous_id.prodMap (periodUnits_quotientMap Y₀ X₀).continuous).comp e.continuous)
    (eq ▸ familyPeriodUnits_surjective X Y)

/-- The true quotient topology of the varying lattice, globally trivialized
over the marked base by the exponentiated flat coordinates. -/
def familyQuotientHomeomorph (hX : Continuous X) (hY : Continuous Y) :
    Quotient (Setoid.ker (familyPeriodUnits X Y)) ≃ₜ S × ((Fin k → ℂˣ) × (Fin k → ℂˣ)) := by
  let F := familyPeriodUnits X Y
  let e : Quotient (Setoid.ker F) ≃ S × ((Fin k → ℂˣ) × (Fin k → ℂˣ)) :=
    Equiv.ofBijective (Quotient.lift F (fun _ _ h => h)) (by
      constructor
      · intro a b h
        induction a using Quotient.inductionOn
        induction b using Quotient.inductionOn
        exact Quotient.sound h
      · intro z
        obtain ⟨v,h⟩ := familyPeriodUnits_surjective X Y z
        exact ⟨Quotient.mk _ v,h⟩)
  refine ⟨e, continuous_quot_lift _ (familyPeriodUnits_quotientMap X Y hX hY).continuous, ?_⟩
  apply (familyPeriodUnits_quotientMap X Y hX hY).continuous_iff.mpr
  have eq : e.symm ∘ F = Quotient.mk (Setoid.ker F) :=
    funext fun x => e.symm_apply_apply (Quotient.mk _ x)
  change Continuous (e.symm ∘ F)
  rw [eq]
  exact continuous_quotient_mk'

@[simp] theorem familyQuotientHomeomorph_mk (hX : Continuous X) (hY : Continuous Y)
    (v : S × Coordinates (Fin k → ℝ)) :
    familyQuotientHomeomorph X Y hX hY (Quotient.mk _ v) = familyPeriodUnits X Y v := rfl

end NonlinearHodge.PaperGeometry.PeriodCoordinates
