import NonlinearBKNMorphism.Cohomology.Dolbeault.CoverDolbeault

/-! # Global Dolbeault classes and the total Čech–Dolbeault complex

Global degree-one classes are actual closed regular forms on the entire space,
modulo differentials of global regular sections. Restriction to an open cover
defines the natural map between these quotient modules. Regularity can be checked on
the cover when the corresponding locality property is supplied.
-/

namespace NonlinearHodge.PaperGeometry.GlobalDolbeault

open TopologicalSpace CoverDolbeault

variable {X : Type*} [TopologicalSpace X] {ι : Type*}
variable {F G H : X → Type*}
  [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
  [∀ x, AddCommGroup (G x)] [∀ x, Module ℂ (G x)]
  [∀ x, AddCommGroup (H x)] [∀ x, Module ℂ (H x)]
  {P : Forms F} {Q : Forms G} {T : Forms H}

/-- Restrict a single global section to every member of the cover. -/
def toCover (U : OpenCover X ι) (P : Forms F) : Section P ⊤ →ₗ[ℂ] C0 P U :=
  LinearMap.pi fun _ => restrict P le_top

theorem toCover_injective (U : OpenCover X ι) (P : Forms F) :
    Function.Injective (toCover U P) := by
  intro a b eq
  apply Subtype.ext
  funext x
  obtain ⟨i, hi⟩ := U.covers x.val
  exact congrArg (fun s : C0 P U => (s i).val ⟨x.val, hi⟩) eq

theorem delta_toCover (U : OpenCover X ι) (P : Forms F) (s : Section P ⊤) :
    delta0 P U (toCover U P s) = 0 := by
  funext i j
  apply Subtype.ext
  funext x
  rw [delta0_apply]
  exact sub_self _

theorem dbar_toCover (U : OpenCover X ι) (D : DolbeaultData P Q T) (s : Section P ⊤) :
    chartwise U D.d0 (toCover U P s) = toCover U Q (D.d0 ⊤ s) := by
  funext i
  exact (D.restrict_d0 (show U.U i ≤ ⊤ from le_top) s).symm

theorem dbar_one_toCover (U : OpenCover X ι) (D : DolbeaultData P Q T) (s : Section Q ⊤) :
    chartwise U D.d1 (toCover U Q s) = toCover U T (D.d1 ⊤ s) := by
  funext i
  exact (D.restrict_d1 (show U.U i ≤ ⊤ from le_top) s).symm

theorem closed_iff_local (U : OpenCover X ι) (D : DolbeaultData P Q T) (s : Section Q ⊤) :
    D.d1 ⊤ s = 0 ↔ chartwise U D.d1 (toCover U Q s) = 0 := by
  rw [dbar_one_toCover]
  constructor
  · intro h
    rw [h, map_zero]
  · intro h
    exact toCover_injective U T (h.trans (map_zero _).symm)

abbrev Closed (D : DolbeaultData P Q T) := LinearMap.ker (D.d1 ⊤)

def boundary (D : DolbeaultData P Q T) : Section P ⊤ →ₗ[ℂ] Closed D :=
  (D.d0 ⊤).codRestrict _ (D.square_zero ⊤)

/-- Two closed forms are cohomologous when their difference has a global
regular primitive. This is the usual relation modulo the image of d₀. -/
def modExacts (D : DolbeaultData P Q T) : Setoid (Closed D) where
  r a b := ∃ t : Section P ⊤, D.d0 ⊤ t = b.val - a.val
  iseqv := {
    refl := fun a => ⟨0, by rw [map_zero, sub_self]⟩
    symm := by
      rintro a b ⟨t, ht⟩
      exact ⟨-t, by rw [map_neg, ht, neg_sub]⟩
    trans := by
      rintro a b c ⟨t, ht⟩ ⟨u, hu⟩
      refine ⟨t + u, ?_⟩
      rw [map_add, ht, hu]
      abel }

abbrev H1 (D : DolbeaultData P Q T) := Quotient (modExacts D)

def classOf (D : DolbeaultData P Q T) (s : Closed D) : H1 D :=
  Quotient.mk (modExacts D) s

theorem class_eq_iff (D : DolbeaultData P Q T) (a b : Closed D) :
    classOf D a = classOf D b ↔ ∃ t : Section P ⊤, D.d0 ⊤ t = b.val - a.val := by
  change Quotient.mk (modExacts D) a = Quotient.mk (modExacts D) b ↔ (modExacts D).r a b
  exact ⟨Quotient.exact, Quotient.sound⟩

/-- A closed global form gives the pure Dolbeault total cycle (0, R|U). -/
def toCycles (U : OpenCover X ι) (D : DolbeaultData P Q T) :
    Closed D →ₗ[ℂ] LinearMap.ker (Extension.totalOne (bicomplex U D)) where
  toFun s := ⟨(0, toCover U Q s.val), by
    change ((delta1 P U) 0, delta0 Q U (toCover U Q s.val) - (overlapwise U D.d0) 0,
      chartwise U D.d1 (toCover U Q s.val)) = (0, 0, 0)
    rw [map_zero, map_zero, delta_toCover, sub_self, dbar_one_toCover, s.property, map_zero]⟩
  map_add' a b := by
    apply Subtype.ext
    exact Prod.ext (zero_add _).symm ((toCover U Q).map_add a.val b.val)
  map_smul' r a := by
    apply Subtype.ext
    exact Prod.ext (smul_zero r).symm ((toCover U Q).map_smul r a.val)

/-- The restriction map descends to cohomology: a global exact form gives the
total boundary of the restricted global primitive. -/
def globalToTotal (U : OpenCover X ι) (D : DolbeaultData P Q T) :
    H1 D → Extension.H1 (bicomplex U D) :=
  @Quotient.lift _ _ (modExacts D) (fun r => Extension.classOf (bicomplex U D) (toCycles U D r)) (by
    intro a b hab
    obtain ⟨t, ht⟩ := hab
    apply (Extension.class_eq_iff _ _ _).2
    refine ⟨toCover U P t, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change delta0 P U (toCover U P t) = 0 - 0
      rw [delta_toCover, sub_zero]
    · change chartwise U D.d0 (toCover U P t) = toCover U Q b.val - toCover U Q a.val
      rw [dbar_toCover, ht, map_sub])

theorem globalToTotal_classOf (U : OpenCover X ι) (D : DolbeaultData P Q T) (s : Closed D) :
    globalToTotal U D (classOf D s) = Extension.classOf (bicomplex U D) (toCycles U D s) := rfl

/-- A global form with local primitives is globally closed. -/
theorem closed_of_local_primitives (U : OpenCover X ι) (D : DolbeaultData P Q T)
    (γ : C0 P U) (r : Section Q ⊤)
    (primitive : (bicomplex U D).dbar0 γ = toCover U Q r) : D.d1 ⊤ r = 0 := by
  apply (closed_iff_local U D r).2
  rw [← primitive]
  exact (bicomplex U D).dolbeault_sq γ

/-- A Čech cycle and a genuinely global Dolbeault class have the same image
in the total complex. The correction γ is the explicit cochain homotopy. -/
theorem cech_eq_global_dolbeault (U : OpenCover X ι) (D : DolbeaultData P Q T)
    (γ : C0 P U) (c : C1 P U) (r : Section Q ⊤)
    (overlap : (bicomplex U D).delta0 γ = -c)
    (primitive : (bicomplex U D).dbar0 γ = toCover U Q r)
    (holo : (bicomplex U D).dbar10 c = 0) :
    Extension.classOf (bicomplex U D)
      ⟨(c, 0), Extension.cech_cycle (bicomplex U D) γ c overlap holo⟩ =
    globalToTotal U D (classOf D ⟨r, closed_of_local_primitives U D γ r primitive⟩) := by
  exact Extension.extension_eq_curvature (bicomplex U D) γ c (toCover U Q r)
    overlap primitive holo

/-- Locality of regularity for a fixed cover, used only when starting with
a raw form or with a compatible family and inferring global regularity. -/
def LocalRegularity (U : OpenCover X ι) (P : Forms F) : Prop :=
  ∀ s : Raw F ⊤, (∀ i, restrictFn (show U.U i ≤ ⊤ from le_top) s ∈ P.regular (U.U i)) →
    s ∈ P.regular ⊤

theorem existsUnique_gluing (U : OpenCover X ι) (Q : Forms G)
    (locality : LocalRegularity U Q) (s : C0 Q U) (overlap : delta0 Q U s = 0) :
    ∃! r : Section Q ⊤, toCover U Q r = s := by
  classical
  choose chart hchart using U.covers
  let raw : Raw G ⊤ := fun x => (s (chart x.val)).val ⟨x.val, hchart x.val⟩
  have agrees (i : ι) : restrictFn (show U.U i ≤ ⊤ from le_top) raw = (s i).val := by
    funext x
    let y : ↥(U.U i ⊓ U.U (chart x.val)) := ⟨x.val, x.property, hchart x.val⟩
    have h := congrArg (fun t : C1 Q U => (t i (chart x.val)).val y) overlap
    exact sub_eq_zero.mp h
  let r : Section Q ⊤ := ⟨raw, locality raw (fun i => (agrees i).symm ▸ (s i).property)⟩
  have hr : toCover U Q r = s := funext fun i => Subtype.ext (agrees i)
  exact ⟨r, hr, fun r' hr' => toCover_injective U Q (hr'.trans hr.symm)⟩

end NonlinearHodge.PaperGeometry.GlobalDolbeault
