import NonlinearBKNMorphism.Geometry.ComplexBundles.TangentSequence

/-! # Pure splittings of the complexified tangent projection -/

noncomputable section

namespace NonlinearHodge.PaperGeometry.ComplexConnections

/-- The conjugate of a complex vector space. The additive group is unchanged
and the scalar action is pulled back along complex conjugation. -/
def Conj (E : Type*) := E

instance {E : Type*} [AddCommGroup E] : AddCommGroup (Conj E) :=
  inferInstanceAs (AddCommGroup E)

instance {E : Type*} [AddCommGroup E] [Module ℂ E] : Module ℂ (Conj E) :=
  Module.compHom E (starRingEnd ℂ)

variable {E B : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup B] [Module ℂ B]

/-- A complex-linear map also acts complex-linearly between conjugate spaces. -/
def conjMap (p : E →ₗ[ℂ] B) : Conj E →ₗ[ℂ] Conj B where
  toFun := p
  map_add' := p.map_add
  map_smul' c v := p.map_smul (starRingEnd ℂ c) v

def toConj {F : Type*} (v : F) : Conj F := v

def ofConj {F : Type*} (v : Conj F) : F := v

theorem ofConj_smul {F : Type*} [AddCommGroup F] [Module ℂ F]
    (c : ℂ) (v : Conj F) : ofConj (c • v) = starRingEnd ℂ c • ofConj v := rfl

theorem toConj_smul {F : Type*} [AddCommGroup F] [Module ℂ F]
    (c : ℂ) (v : F) : toConj (F := F) (c • v) = starRingEnd ℂ c • toConj (F := F) v := by
  apply (show Function.Injective (@ofConj F) from fun _ _ h => h)
  have h := ofConj_smul (F := F) (starRingEnd ℂ c) (toConj (F := F) v)
  have hh : starRingEnd ℂ (starRingEnd ℂ c) = c := by simp only [starRingEnd_apply, star_star]
  rw [hh] at h
  exact h.symm

def unconjMap (p : Conj E →ₗ[ℂ] Conj B) : E →ₗ[ℂ] B where
  toFun v := ofConj (p (toConj v))
  map_add' := p.map_add
  map_smul' c v := by
    change ofConj (p (toConj (c • v))) = c • ofConj (p (toConj v))
    simp only [toConj_smul, map_smul, RingHom.id_apply, ofConj_smul, starRingEnd_apply, star_star]

@[simp] theorem unconj_conjMap (p : E →ₗ[ℂ] B) : unconjMap (conjMap p) = p := rfl

@[simp] theorem conj_unconjMap (p : Conj E →ₗ[ℂ] Conj B) : conjMap (unconjMap p) = p := rfl

/-- Complexification written as the sum of its holomorphic and conjugate
summands. The two slots have distinct complex scalar actions. -/
abbrev SplitComplexification (E : Type*) := E × Conj E

/-- Complexification of a projection in the split decomposition. -/
def projection (df : E →ₗ[ℂ] B) : SplitComplexification E →ₗ[ℂ] SplitComplexification B :=
  df.prodMap (conjMap df)

def RightInverse (df : E →ₗ[ℂ] B) :=
  {s : B →ₗ[ℂ] E // ∀ v, df (s v) = v}

/-- A fiber of the space of pure complex connections. Purity asserts that
the two summands of the base lift into the corresponding total summands. -/
def PureSplitting (df : E →ₗ[ℂ] B) :=
  {s : SplitComplexification B →ₗ[ℂ] SplitComplexification E //
    (∀ v, projection df (s v) = v) ∧
    (∀ b : B, (s (b, 0)).2 = 0) ∧ (∀ b : Conj B, (s (0, b)).1 = 0)}

variable (df : E →ₗ[ℂ] B)

/-- The two lifts define a pure complex connection. -/
def ofLifts (a b : RightInverse df) : PureSplitting df :=
  ⟨a.val.prodMap (conjMap b.val), by
    refine ⟨?_, ?_, ?_⟩
    · intro v
      exact Prod.ext (a.property v.1) (b.property v.2)
    · intro v
      exact map_zero (conjMap b.val)
    · intro v
      exact map_zero a.val⟩

def holomorphicBlock (s : PureSplitting df) : RightInverse df :=
  ⟨(LinearMap.fst ℂ E (Conj E)).comp (s.val.comp (LinearMap.inl ℂ B (Conj B))),
    fun v => congrArg Prod.fst (s.property.1 (v, 0))⟩

def conjugateBlock (s : PureSplitting df) : RightInverse df :=
  ⟨unconjMap ((LinearMap.snd ℂ E (Conj E)).comp (s.val.comp (LinearMap.inr ℂ B (Conj B)))),
    fun v => congrArg Prod.snd (s.property.1 (0, v))⟩

/-- The block representation used for a pure connection is equivalent to
an actual splitting of the complexified differential that preserves type. -/
def pureSplittingEquiv : PureSplitting df ≃ RightInverse df × RightInverse df where
  toFun s := (holomorphicBlock df s, conjugateBlock df s)
  invFun p := ofLifts df p.1 p.2
  right_inv p := by
    apply Prod.ext <;> apply Subtype.ext <;> apply LinearMap.ext <;> intro v <;> rfl
  left_inv s := by
    apply Subtype.ext
    apply LinearMap.ext
    rintro ⟨b, c⟩
    have hs : s.val (b, c) = s.val (b, 0) + s.val (0, c) := by
      rw [← map_add]
      congr 1
      simp
    rw [hs]
    apply Prod.ext
    · change (s.val (b, 0)).1 = (s.val (b, 0)).1 + (s.val (0, c)).1
      rw [s.property.2.2, add_zero]
    · change (s.val (0, c)).2 = (s.val (b, 0)).2 + (s.val (0, c)).2
      rw [s.property.2.1, zero_add]

end NonlinearHodge.PaperGeometry.ComplexConnections
