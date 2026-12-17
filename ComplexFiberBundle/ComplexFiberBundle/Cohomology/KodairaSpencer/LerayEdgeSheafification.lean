import ComplexFiberBundle.Cohomology.KodairaSpencer.LerayCohomologySheaves

noncomputable section
namespace NzLean.HolomorphicConnections.LerayEdge
open TopologicalSpace
universe u
variable {X S A B : Type u} [TopologicalSpace X] [TopologicalSpace S]
  [AddCommGroup A] [AddCommGroup B]
variable {O : Rings X} {D : Rings S}

namespace RingedMap

variable (p : RingedMap O D)

/-- X_V in the paper. -/
def pre (V : Opens S) : Opens X :=
  ⟨p.base ⁻¹' (V : Set S), V.2.preimage p.continuous⟩

theorem pre_mono {U V : Opens S} (i : U ≤ V) : p.pre U ≤ p.pre V := by
  intro x hx
  exact i hx

/-- The pushed-forward resolution on opens. Its degree-one section
cohomology is H¹(X_V,G|X_V). -/
def image (G : Coeff O) : Family S G.C1 where
  obj V := G.complex.obj (p.pre V)
  rz := by
    intro U V i
    exact G.complex.rz (p.pre_mono i)
  rb := by
    intro U V i
    exact G.complex.rb (p.pre_mono i)

/-- The first higher direct image computed as the cohomology sheaf
of the pushed-forward resolution. -/
abbrev R1 (G : Coeff O) (V : Opens S) := (p.image G).Coh V

theorem stalk_cycles (G : Coeff O) (s : S) (z : G.C1) :
    z ∈ ((p.image G).fiber s).Z ↔
      ∃ V : Opens S, s ∈ V ∧ ∀ x : X, p.base x ∈ V → G.d1 z x = 0 := Iff.rfl

theorem stalk_boundaries (G : Coeff O) (s : S) (z : G.C1) :
    z ∈ ((p.image G).fiber s).B ↔
      ∃ a : G.C0, ∃ V : Opens S, s ∈ V ∧
        ∀ x : X, p.base x ∈ V → z x = G.d0 a x := by
  constructor
  · rintro ⟨V, hv, a, ha⟩
    exact ⟨a, V, hv, ha⟩
  · rintro ⟨a, V, hv, ha⟩
    exact ⟨V, hv, a, ha⟩

def pushTransform {G H : Coeff O} {V : Opens S}
    (T : Transform G.complex H.complex (p.pre V)) :
    Transform (p.image G) (p.image H) V where
  f := T.f
  z := fun U i => T.z (p.pre U) (p.pre_mono i)
  b := fun U i => T.b (p.pre U) (p.pre_mono i)

/-- The global comparison induced by a coefficient-sheaf morphism. -/
def comparison {G H : Coeff O} (φ : SheafMap G H) :
    Transform (p.image G) (p.image H) ⊤ :=
  p.pushTransform (V := ⊤) (G.induce (p.pre ⊤) (G.mapZero φ)
    (fun x _ a ha => G.mapZero_vanish φ x a ha))

def coefficients (V : Opens S) {G H : Coeff O} (φ : SheafMap G H) :
    Transform (p.image G) (p.image H) V :=
  (p.comparison φ).narrow (le_top : V ≤ ⊤)

/-- The local structure-sheaf action induced by pullback to X_V. -/
def scalar (G : Coeff O) (V : Opens S) (r : D.Sections V) :
    Transform (p.image G) (p.image G) V :=
  p.pushTransform (G.induce (p.pre V)
    (G.scalarZero (fun x => p.pull x (r.1 (p.base x)))) (by
      intro x hx a ha
      exact G.scalarZero_vanish _ x (p.reg x r.1 (r.2.1 (p.base x) hx)) a ha))

/-!
The horizontal resolution on S. Each pushed-forward cochain sheaf is
a product of skyscrapers indexed by points of X, supported at their
images in S. A stalk representative at s is therefore a family on X
modulo equality over the inverse image of a neighborhood of s.
-/

section Rows

variable {E : X → Type u} [∀ x, AddCommGroup (E x)]

/-- Equality of two representatives in the stalk at s. -/
def agrees (s : S) (a b : (x : X) → E x) : Prop :=
  ∃ U : Opens S, s ∈ U ∧ ∀ x : X, p.base x ∈ U → a x = b x

/-- Equality at s in the cokernel of the augmentation of the Godement
row. The difference is locally represented by one original section. -/
def rowRel (s : S) (a b : S → (x : X) → E x) : Prop :=
  ∃ U : Opens S, s ∈ U ∧ ∃ c : (x : X) → E x,
    ∀ t ∈ U, p.agrees t (a t) (b t + c)

/-- Exactness at column zero on global sections. Reading the component
at the image of each point gives a global section. -/
theorem row_zero (a : S → (x : X) → E x) :
    (∀ s, p.rowRel s a 0) ↔ ∃ c : (x : X) → E x, ∀ s, p.agrees s (a s) c := by
  constructor
  · intro h
    let c : (x : X) → E x := fun x => a (p.base x) x
    refine ⟨c, ?_⟩
    intro s
    obtain ⟨U, hu, b, hb⟩ := h s
    obtain ⟨V, hv, hV⟩ := hb s hu
    refine ⟨U ⊓ V, ⟨hu, hv⟩, ?_⟩
    intro x hx
    obtain ⟨W, hw, hW⟩ := hb (p.base x) hx.1
    exact (hV x hx.2).trans (hW x hw).symm
  · rintro ⟨c, hc⟩ s
    refine ⟨⊤, by trivial, c, ?_⟩
    intro t ht
    obtain ⟨V, hv, h⟩ := hc t
    refine ⟨V, hv, ?_⟩
    intro x hx
    exact (h x hx).trans (zero_add (c x)).symm

/-- Exactness at column one on global sections. Local representatives
of a horizontal cycle can be normalized by subtracting their diagonal
values. The normalized representatives agree as germs. -/
theorem row_one (b : S → S → (x : X) → E x)
    (h : ∀ s : S, ∃ U : Opens S, s ∈ U ∧ ∃ a : S → (x : X) → E x,
      ∀ t ∈ U, p.rowRel t (b t) a) :
    ∃ c : S → (x : X) → E x, ∀ s, p.rowRel s (b s) c := by
  let c : S → (x : X) → E x := fun t x => b t t x - b t (p.base x) x
  refine ⟨c, ?_⟩
  intro s
  obtain ⟨U, hu, a, ha⟩ := h s
  obtain ⟨W, hw, m, hm⟩ := ha s hu
  refine ⟨U ⊓ W, ⟨hu, hw⟩, fun x => m x + a (p.base x) x, ?_⟩
  intro t ht
  obtain ⟨V, hv, n, hn⟩ := ha t ht.1
  obtain ⟨L, hl, hL⟩ := hm t ht.2
  obtain ⟨T, ht', hT⟩ := hn t hv
  refine ⟨L ⊓ (V ⊓ T), ⟨hl, hv, ht'⟩, ?_⟩
  intro x hx
  obtain ⟨Y, hy, hY⟩ := hn (p.base x) hx.2.1
  have e₁ : b s t x = a t x + m x := hL x hx.1
  have e₂ : b t t x = a t x + n x := hT x hx.2.2
  have e₃ : b t (p.base x) x = a (p.base x) x + n x := hY x hy
  change b s t x = (b t t x - b t (p.base x) x) + (m x + a (p.base x) x)
  rw [e₁, e₂, e₃]
  abel

/-- Families in column zero coming from one global representative in N. -/
def globalReps (N : AddSubgroup ((x : X) → E x)) :
    AddSubgroup (S → (x : X) → E x) where
  carrier := {a | ∃ z, z ∈ N ∧ ∀ s, p.agrees s (a s) z}
  zero_mem' := by
    refine ⟨0, N.zero_mem, ?_⟩
    intro s
    exact ⟨⊤, by trivial, fun _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨z, hz, h⟩ ⟨w, hw, k⟩
    refine ⟨z + w, N.add_mem hz hw, ?_⟩
    intro s
    obtain ⟨U, hu, hU⟩ := h s
    obtain ⟨V, hv, hV⟩ := k s
    refine ⟨U ⊓ V, ⟨hu, hv⟩, ?_⟩
    intro x hx
    change a s x + b s x = z x + w x
    rw [hU x hx.1, hV x hx.2]
  neg_mem' := by
    rintro a ⟨z, hz, h⟩
    refine ⟨-z, N.neg_mem hz, ?_⟩
    intro s
    obtain ⟨U, hu, hU⟩ := h s
    exact ⟨U, hu, fun x hx => congrArg Neg.neg (hU x hx)⟩

end Rows

/-- The vertical differential respects equality of stalk representatives. -/
theorem d0_agrees (G : Coeff O) (s : S) (a b : G.C0)
    (h : p.agrees s a b) : p.agrees s (G.d0 a) (G.d0 b) := by
  obtain ⟨U, hu, hab⟩ := h
  have hzero : ∀ x ∈ p.pre U, G.d0 (a - b) x = 0 := by
    refine (G.exactAtZero (p.pre U) (a - b)).mpr
      ⟨0, fun x _ => (G.charts.ok x).zero_mem, ?_⟩
    intro x hx
    change a x - b x = G.inc 0 x
    rw [map_zero G.inc]
    exact sub_eq_zero.mpr (hab x hx)
  refine ⟨U, hu, ?_⟩
  intro x hx
  have hz := hzero x hx
  rw [map_sub] at hz
  change G.d0 a x - G.d0 b x = 0 at hz
  exact sub_eq_zero.mp hz

/-- The horizontal relation used to compute E₂⁰¹ is exactly vanishing
of the horizontal differential modulo a vertical boundary in column one. -/
theorem horizontal_criterion (G : Coeff O) (s : S) (z : S → G.C1) :
    z ∈ (p.image G).horizontalRelations s ↔
      ∃ b : S → G.C0, p.rowRel s z (fun t => G.d0 (b t)) := by
  constructor
  · rintro ⟨U, hu, a, h⟩
    have lift (t : S) : ∃ b : G.C0, t ∈ U → p.agrees t (z t - a) (G.d0 b) := by
      by_cases ht : t ∈ U
      · obtain ⟨b, hb⟩ := (p.stalk_boundaries G t (z t - a)).mp (h t ht)
        exact ⟨b, fun _ => hb⟩
      · exact ⟨0, fun ht' => (ht ht').elim⟩
    let b : S → G.C0 := fun t => Classical.choose (lift t)
    refine ⟨b, U, hu, a, ?_⟩
    intro t ht
    obtain ⟨V, hv, hV⟩ := Classical.choose_spec (lift t) ht
    refine ⟨V, hv, ?_⟩
    intro x hx
    have e : z t x - a x = G.d0 (b t) x := hV x hx
    exact sub_eq_iff_eq_add.mp e
  · rintro ⟨b, U, hu, a, h⟩
    refine ⟨U, hu, a, ?_⟩
    intro t ht
    obtain ⟨V, hv, hV⟩ := h t ht
    refine (p.stalk_boundaries G t (z t - a)).mpr ⟨b t, V, hv, ?_⟩
    intro x hx
    have e : z t x = G.d0 (b t) x + a x := hV x hx
    exact sub_eq_iff_eq_add.mpr e

/-!
Total degree one consists of a vertical cochain in column zero and a
horizontal cochain in column one. By `row_one` every horizontally
closed second component has a lift c in column zero. For the total
differential δ + (−1)^p d the mixed equation is δ(z − dc) = 0.
The following presentation uses these lifts, and the two equivalences
below verify both the cocycle and coboundary conditions.
-/

abbrev TotalCochain (G : Coeff O) (T : Type u) := (T → G.C1) × (T → G.C0)

def correct (G : Coeff O) (T : Type u) : TotalCochain G T →+ (T → G.C1) where
  toFun c s := c.1 s - G.d0 (c.2 s)
  map_zero' := by
    funext s
    change (0 : G.C1) - G.d0 0 = 0
    rw [map_zero G.d0]
    exact sub_zero (0 : G.C1)
  map_add' := by
    intro a b
    funext s
    change (a.1 s + b.1 s) - G.d0 (a.2 s + b.2 s) =
      (a.1 s - G.d0 (a.2 s)) + (b.1 s - G.d0 (b.2 s))
    rw [map_add G.d0]
    abel

def total (G : Coeff O) : Stage (TotalCochain G S) where
  Z := (p.globalReps (G.cycles ⊤)).comap (correct G S)
  B := (p.globalReps (G.boundaries ⊤)).comap (correct G S)
  inclusion := by
    rintro c ⟨a, ha, h⟩
    exact ⟨a, (G.complex.obj ⊤).inclusion ha, h⟩

theorem corrected_germ (G : Coeff O) (c : TotalCochain G S) (a : G.C1)
    (h : ∀ s, p.agrees s (correct G S c s) a) (s : S) :
    c.1 s - a ∈ ((p.image G).fiber s).B := by
  obtain ⟨V, hv, f⟩ := h s
  refine (p.stalk_boundaries G s (c.1 s - a)).mpr ⟨c.2 s, V, hv, ?_⟩
  intro x hx
  have e : c.1 s x - G.d0 (c.2 s) x = a x := f x hx
  change c.1 s x - a x = G.d0 (c.2 s) x
  rw [← e]
  abel

theorem column_cycle (G : Coeff O) (c : TotalCochain G S)
    (h : c ∈ (p.total G).Z) : c.1 ∈ (p.image G).vertical.Z := by
  obtain ⟨a, ha, he⟩ := h
  intro s
  have ha' : a ∈ ((p.image G).fiber s).Z := ⟨⊤, by trivial, ha⟩
  have h' : c.1 s - a + a ∈ ((p.image G).fiber s).Z :=
    ((p.image G).fiber s).Z.add_mem
      (((p.image G).fiber s).inclusion (p.corrected_germ G c a he s)) ha'
  rw [sub_add_cancel (c.1 s) a] at h'
  exact h'

theorem column_boundary (G : Coeff O) (c : TotalCochain G S)
    (h : c ∈ (p.total G).B) : c.1 ∈ (p.image G).vertical.B := by
  obtain ⟨a, ha, he⟩ := h
  intro s
  have ha' : a ∈ ((p.image G).fiber s).B := ⟨⊤, by trivial, ha⟩
  have h' : c.1 s - a + a ∈ ((p.image G).fiber s).B :=
    ((p.image G).fiber s).B.add_mem (p.corrected_germ G c a he s) ha'
  rw [sub_add_cancel (c.1 s) a] at h'
  exact h'

/-- The total cocycle equations in the lifted presentation. -/
theorem totalCycle_iff (G : Coeff O) (c : TotalCochain G S) :
    c ∈ (p.total G).Z ↔ c.1 ∈ (p.image G).vertical.Z ∧
      ∀ s, p.rowRel s (correct G S c) 0 := by
  constructor
  · intro h
    refine ⟨p.column_cycle G c h, (p.row_zero (correct G S c)).mpr ?_⟩
    obtain ⟨a, ha, he⟩ := h
    exact ⟨a, he⟩
  · rintro ⟨hz, hr⟩
    obtain ⟨a, h⟩ := (p.row_zero (correct G S c)).mp hr
    refine ⟨a, ?_, h⟩
    intro x hx
    have h₁ : a ∈ ((p.image G).fiber (p.base x)).Z := by
      have h' : c.1 (p.base x) - (c.1 (p.base x) - a) ∈
          ((p.image G).fiber (p.base x)).Z :=
        ((p.image G).fiber (p.base x)).Z.sub_mem (hz (p.base x))
          (((p.image G).fiber (p.base x)).inclusion
            (p.corrected_germ G c a h (p.base x)))
      rw [show c.1 (p.base x) - (c.1 (p.base x) - a) = a by abel] at h'
      exact h'
    obtain ⟨V, hv, hV⟩ := (p.stalk_cycles G (p.base x) a).mp h₁
    exact hV x hv

/-- A total boundary has a degree-zero primitive b. Its two components
are db and δb, with equality in the respective Godement terms. -/
theorem totalBoundary_iff (G : Coeff O) (c : TotalCochain G S) :
    c ∈ (p.total G).B ↔ ∃ b : S → G.C0,
      (∀ s, p.agrees s (c.1 s) (G.d0 (b s))) ∧
        ∀ s, p.rowRel s (b - c.2) 0 := by
  constructor
  · rintro ⟨a, ⟨g, hg⟩, h⟩
    let b : S → G.C0 := fun s => g + c.2 s
    refine ⟨b, ?_, (p.row_zero (b - c.2)).mpr ?_⟩
    · intro s
      obtain ⟨U, hu, f⟩ := h s
      refine ⟨U, hu, ?_⟩
      intro x hx
      have e : c.1 s x - G.d0 (c.2 s) x = G.d0 g x :=
        (f x hx).trans (hg x (by trivial))
      change c.1 s x = G.d0 (g + c.2 s) x
      rw [map_add G.d0]
      exact sub_eq_iff_eq_add.mp e
    · refine ⟨g, ?_⟩
      intro s
      refine ⟨⊤, by trivial, ?_⟩
      intro x hx
      change g x + c.2 s x - c.2 s x = g x
      abel
  · rintro ⟨b, hb, hr⟩
    obtain ⟨g, hg⟩ := (p.row_zero (b - c.2)).mp hr
    refine ⟨G.d0 g, ⟨g, fun _ _ => rfl⟩, ?_⟩
    intro s
    obtain ⟨U, hu, f⟩ := hb s
    obtain ⟨V, hv, k⟩ := p.d0_agrees G s (b s - c.2 s) g (hg s)
    refine ⟨U ⊓ V, ⟨hu, hv⟩, ?_⟩
    intro x hx
    change c.1 s x - G.d0 (c.2 s) x = G.d0 g x
    have e := k x hx.2
    rw [map_sub G.d0] at e
    rw [f x hx.1]
    exact e

/-- Column-zero projection on total cohomology. -/
def totalProjection (G : Coeff O) : (p.total G).H →+ (p.image G).vertical.H :=
  (p.total G).send (p.image G).vertical
    { toFun := fun c => c.1
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    (p.column_cycle G) (p.column_boundary G)

theorem totalProjection_mem (G : Coeff O) (a : (p.total G).H) :
    p.totalProjection G a ∈ (p.image G).E2 := by
  obtain ⟨c, hc, rfl⟩ := (p.total G).representative a
  intro s
  refine ((p.image G).horizontal_zero s c.1 (p.column_cycle G c hc)).mpr ?_
  obtain ⟨a, ha, h⟩ := hc
  exact ⟨⊤, by trivial, a, fun t _ => p.corrected_germ G c a h t⟩

def edgeToE2 (G : Coeff O) : (p.total G).H →+ (↥(p.image G).E2) where
  toFun a := ⟨p.totalProjection G a, p.totalProjection_mem G a⟩
  map_zero' := Subtype.ext (map_zero (p.totalProjection G))
  map_add' a b := Subtype.ext (map_add (p.totalProjection G) a b)

/-- The edge obtained by projection and the identification of E₂⁰¹. -/
def totalEdge (G : Coeff O) : (p.total G).H →+ p.R1 G ⊤ :=
  (p.image G).E2Sections.comp (p.edgeToE2 G)

/-- The augmentation from global cochains to the double complex. -/
def diagonalPair (G : Coeff O) (T : Type u) : G.C1 →+ TotalCochain G T where
  toFun a := (fun _ => a, 0)
  map_zero' := rfl
  map_add' := by
    intro a b
    apply Prod.ext
    · rfl
    · change (0 : T → G.C0) = 0 + 0
      exact (add_zero (0 : T → G.C0)).symm

theorem correct_diagonal (G : Coeff O) (T : Type u) (a : G.C1) (t : T) :
    correct G T (diagonalPair G T a) t = a := by
  change a - G.d0 0 = a
  rw [map_zero G.d0]
  exact sub_zero a

theorem diagonal_mem (G : Coeff O) (N : AddSubgroup G.C1) (a : G.C1)
    (ha : a ∈ N) : correct G S (diagonalPair G S a) ∈ p.globalReps N := by
  refine ⟨a, ha, ?_⟩
  intro s
  refine ⟨⊤, by trivial, ?_⟩
  intro x hx
  exact congrArg (fun z : G.C1 => z x) (correct_diagonal G S a s)

theorem diagonal_reflect (G : Coeff O) (N : AddSubgroup G.C1) (a : G.C1)
    (h : correct G S (diagonalPair G S a) ∈ p.globalReps N) : a ∈ N := by
  obtain ⟨b, hb, he⟩ := h
  have e : a = b := by
    funext x
    obtain ⟨U, hu, hU⟩ := he (p.base x)
    exact (congrArg (fun z : G.C1 => z x)
      (correct_diagonal G S a (p.base x))).symm.trans (hU x hu)
  rw [e]
  exact hb

def augmentation (G : Coeff O) : G.H1 ⊤ →+ (p.total G).H :=
  (G.complex.obj ⊤).send (p.total G) (diagonalPair G S)
    (p.diagonal_mem G (G.cycles ⊤)) (p.diagonal_mem G (G.boundaries ⊤))

/-- The degree-one abutment comparison. A total cycle differs from
the augmentation of its corrected global cycle by a total boundary. -/
theorem augmentation_bijective (G : Coeff O) : Function.Bijective (p.augmentation G) := by
  constructor
  · intro α β h
    obtain ⟨z, hz, rfl⟩ := (G.complex.obj ⊤).representative α
    obtain ⟨w, hw, rfl⟩ := (G.complex.obj ⊤).representative β
    have hz' : diagonalPair G S z ∈ (p.total G).Z :=
      p.diagonal_mem G (G.cycles ⊤) z hz
    have hw' : diagonalPair G S w ∈ (p.total G).Z :=
      p.diagonal_mem G (G.cycles ⊤) w hw
    have mem : diagonalPair G S z - diagonalPair G S w ∈ (p.total G).B :=
      ((p.total G).cl_eq (z := diagonalPair G S z) (w := diagonalPair G S w)
        (hz := hz') (hw := hw')).mp h
    refine ((G.complex.obj ⊤).cl_eq (z := z) (w := w) (hz := hz) (hw := hw)).mpr ?_
    apply p.diagonal_reflect G (G.boundaries ⊤) (z - w)
    rw [map_sub (diagonalPair G S)]
    exact mem
  · intro α
    obtain ⟨c, hc, rfl⟩ := (p.total G).representative α
    have data : ∃ a : G.C1, a ∈ G.cycles ⊤ ∧
        ∀ s, p.agrees s (correct G S c s) a := hc
    obtain ⟨a, ha, h⟩ := data
    refine ⟨(G.complex.obj ⊤).cl a ha, ?_⟩
    have hd : diagonalPair G S a ∈ (p.total G).Z :=
      p.diagonal_mem G (G.cycles ⊤) a ha
    refine ((p.total G).cl_eq (z := diagonalPair G S a) (w := c)
      (hz := hd) (hw := hc)).mpr ?_
    refine ⟨0, (G.boundaries ⊤).zero_mem, ?_⟩
    intro s
    obtain ⟨V, hv, hV⟩ := h s
    refine ⟨V, hv, ?_⟩
    intro x hx
    have e : correct G S (diagonalPair G S a - c) s x =
        a x - correct G S c s x := by
      rw [map_sub (correct G S)]
      change correct G S (diagonalPair G S a) s x - correct G S c s x =
        a x - correct G S c s x
      rw [correct_diagonal]
    exact e.trans (sub_eq_zero.mpr (hV x hx).symm)

/-- The degree-one Leray edge morphism from H¹(X,G) to H⁰(S,R¹p_*G).
The source is identified with the abutment by the augmentation above. -/
def edge (G : Coeff O) : G.H1 ⊤ →+ p.R1 G ⊤ :=
  (p.totalEdge G).comp (p.augmentation G)

/-- Projecting the augmented global cocycle gives its class in the
stalk complex at every base point. -/
theorem edge_on_cocycles (G : Coeff O) (z : G.C1) (hz : z ∈ G.cycles ⊤) (s : S) :
    (p.edge G ((G.complex.obj ⊤).cl z hz)).1 ⟨s, by trivial⟩ =
      ((p.image G).fiber s).cl z ⟨⊤, by trivial, hz⟩ := rfl

theorem edge_value (G : Coeff O) (a : G.H1 ⊤) :
    p.edge G a = (p.image G).cohom.unit ⊤ a := by
  obtain ⟨z, hz, rfl⟩ := (G.complex.obj ⊤).representative a
  apply Subtype.ext
  funext s
  exact p.edge_on_cocycles G z hz s.1

/-- The sheafification unit followed by the canonical comparison. -/
def eta (G : Coeff O) (V : Opens S) : G.H1 (p.pre V) →+ p.R1 G V :=
  ((p.image G).canonical V).toAddMonoidHom.comp ((p.image G).associated.unit V)

theorem eta_value (G : Coeff O) (V : Opens S) (a : G.H1 (p.pre V)) :
    p.eta G V a = (p.image G).cohom.unit V a :=
  (p.image G).canonical_unit V a

theorem eta_natural {G H : Coeff O} (φ : SheafMap G H) (V : Opens S)
    (a : G.H1 (p.pre V)) :
    (p.coefficients V φ).onCoh (p.eta G V a) =
      p.eta H V ((p.coefficients V φ).onClass le_rfl a) := by
  have h := congrArg (fun t : p.R1 G V => (p.coefficients V φ).onCoh t)
    (p.eta_value G V a)
  exact h.trans (((p.coefficients V φ).onCoh_unit a).trans
    (p.eta_value H V ((p.coefficients V φ).onClass le_rfl a)).symm)

theorem edge_natural {G H : Coeff O} (φ : SheafMap G H) (a : G.H1 ⊤) :
    (p.coefficients ⊤ φ).onCoh (p.edge G a) =
      p.edge H ((p.coefficients ⊤ φ).onClass le_rfl a) := by
  have h := congrArg (fun t : p.R1 G ⊤ => (p.coefficients ⊤ φ).onCoh t)
    (p.edge_value G a)
  exact h.trans (((p.coefficients ⊤ φ).onCoh_unit a).trans
    (p.edge_value H ((p.coefficients ⊤ φ).onClass le_rfl a)).symm)

end RingedMap

/-- The sheafification of V ↦ H¹(X_V,G|X_V) is canonically R¹p_*G.
The isomorphisms commute with open restrictions, coefficient morphisms
and the local structure-sheaf action. They identify the sheafification
units with η. The last conjunct is the edge restriction formula used
in the proof of Lemma 3.6 of Li–Sheng. -/
theorem degreeOneSheafification (p : RingedMap O D) :
    ∃ e : ∀ (G : Coeff O) (V : Opens S), (p.image G).Sharp V ≃+ p.R1 G V,
      (∀ (G : Coeff O) (U V : Opens S) (i : U ≤ V) (t : (p.image G).Sharp V),
        (p.image G).cohom.restrict i (e G V t) =
          e G U ((p.image G).associated.restrict i t)) ∧
      (∀ (G H : Coeff O) (φ : SheafMap G H) (V : Opens S)
          (t : (p.image G).Sharp V),
        e H V ((p.coefficients V φ).onSharp t) =
          (p.coefficients V φ).onCoh (e G V t)) ∧
      (∀ (G : Coeff O) (V : Opens S) (r : D.Sections V)
          (t : (p.image G).Sharp V),
        e G V ((p.scalar G V r).onSharp t) = (p.scalar G V r).onCoh (e G V t)) ∧
      (∀ (G : Coeff O) (V : Opens S) (a : G.H1 (p.pre V)),
        e G V ((p.image G).associated.unit V a) = p.eta G V a) ∧
      (∀ (G : Coeff O) (α : G.H1 ⊤) (V : Opens S),
        (p.image G).cohom.restrict (le_top : V ≤ ⊤) (p.edge G α) =
          p.eta G V (G.complex.res (le_top : p.pre V ≤ ⊤) α)) := by
  refine ⟨fun G V => (p.image G).canonical V, ?_, ?_, ?_, ?_, ?_⟩
  · intro G U V i t
    exact (p.image G).canonical_res i t
  · intro G H φ V t
    exact (p.coefficients V φ).natural t
  · intro G V r t
    exact (p.scalar G V r).natural t
  · intro G V a
    rfl
  · intro G α V
    have h := congrArg
      (fun t : p.R1 G ⊤ => (p.image G).cohom.restrict (le_top : V ≤ ⊤) t)
      (p.edge_value G α)
    exact h.trans (((p.image G).cohom.unit_res (le_top : V ≤ ⊤) α).trans
      (p.eta_value G V (G.complex.res (le_top : p.pre V ≤ ⊤) α)).symm)

end NzLean.HolomorphicConnections.LerayEdge

end
