import ComplexFiberBundle.Analysis.ComplexAnalysis.HolomorphicColumns

/-! # The ring of holomorphic functions on a base open and its pullback action -/

noncomputable section
open CategoryTheory TopologicalSpace
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.HolomorphicFrames

universe u
variable {S : Type u} [TopologicalSpace S] {B : Type u} [NormedAddCommGroup B]
  [NormedSpace ℂ B] [ChartedSpace B S]

/-- Holomorphic scalar functions on an open, expressed by local representatives in S. -/
def ScalarRegular (O : Opens S) (a : O → ℂ) : Prop :=
  ∀ s : O, ∃ g : S → ℂ, MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,ℂ) g s.val ∧
    ∃ (D : Opens S) (_ : s.val ∈ D) (h : D ≤ O), ∀ y : D, g y.val = a ⟨y.val, h y.property⟩

/-- In any common holomorphic trivialization, pairing a holomorphic covector
and vector gives a holomorphic function on the base open. -/
theorem scalarRegular_pair {κ : Type u} {C : CoverDolbeault.OpenCover S κ}
    {G : S → Type u} [∀ s, AddCommGroup (G s)] [∀ s, Module ℂ (G s)]
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (A : Frames (X := TopCat.of S) C G W) {O : Opens S}
    {q : (s : O) → Module.Dual ℂ (G s.val)} {v : (s : O) → G s.val}
    (hq : Regular (E := B) (dualFrames A) q) (hv : Regular (E := B) A v) :
    ScalarRegular (B := B) O (fun s => q s (v s)) := by
  intro s
  obtain ⟨i,hi⟩ := C.covers s.val
  obtain ⟨g,hg,D,hD,hd,hDi,eg⟩ := hq s i hi
  obtain ⟨j,hj,J,hJ,hjO,hJi,ej⟩ := hv s i hi
  refine ⟨fun y => g y (j y), ?_, D ⊓ J, ⟨hD,hJ⟩, inf_le_left.trans hd, ?_⟩
  · have hpair := (mdifferentiableAt_prod_module_iff (fun y => (g y,j y))).2 ⟨hg,hj⟩
    have hc : DifferentiableAt ℂ (fun z : (W →L[ℂ] ℂ) × W => z.1 z.2) (g s.val,j s.val) :=
      differentiableAt_fst.clm_apply differentiableAt_snd
    exact (mdifferentiableAt_iff_differentiableAt.mpr hc).comp s.val hpair
  · intro y
    have e₁ := eg ⟨y.val,y.property.1⟩
    have e₂ := ej ⟨y.val,y.property.2⟩
    dsimp only at e₁ e₂ ⊢
    rw [e₁,e₂,dualFrames_apply,LinearEquiv.symm_apply_apply]

variable (B) in
def holomorphicScalars (O : Opens S) : Subring (O → ℂ) where
  carrier := {a | ScalarRegular (B := B) O a}
  zero_mem' := fun s => ⟨0, mdifferentiableAt_const, O, s.property, le_rfl, fun _ => rfl⟩
  one_mem' := fun s => ⟨1, mdifferentiableAt_const, O, s.property, le_rfl, fun _ => rfl⟩
  neg_mem' := by
    intro a ha s
    obtain ⟨g,hg,D,hD,hd,eq⟩ := ha s
    exact ⟨-g,hg.neg,D,hD,hd,fun y => congrArg Neg.neg (eq y)⟩
  add_mem' := by
    intro a b ha hb s
    obtain ⟨g,hg,D,hD,hd,eg⟩ := ha s
    obtain ⟨j,hj,J,hJ,hjO,ej⟩ := hb s
    exact ⟨g+j,hg.add hj,D ⊓ J,⟨hD,hJ⟩,inf_le_left.trans hd,fun y =>
      congrArg₂ (· + ·) (eg ⟨y.val,y.property.1⟩) (ej ⟨y.val,y.property.2⟩)⟩
  mul_mem' := by
    intro a b ha hb s
    obtain ⟨g,hg,D,hD,hd,eg⟩ := ha s
    obtain ⟨j,hj,J,hJ,hjO,ej⟩ := hb s
    exact ⟨g*j,hg.mul hj,D ⊓ J,⟨hD,hJ⟩,inf_le_left.trans hd,fun y =>
      congrArg₂ (· * ·) (eg ⟨y.val,y.property.1⟩) (ej ⟨y.val,y.property.2⟩)⟩

variable {X : TopCat.{u}} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] (p : X ⟶ TopCat.of S)
  {F : X → Type u} [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {ι : Type u} {C : CoverDolbeault.OpenCover X ι} (A : Frames C F V)

theorem regular_smul_pull (hp : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,B) p)
    {O : Opens S} (a : holomorphicScalars B O)
    {s : (x : (Opens.map p).obj O) → F x.val} (hs : Regular (E := E) A s) :
    Regular (E := E) A (fun x : (Opens.map p).obj O => a.val ⟨p x.val,x.property⟩ • s x) := by
  intro x i hx
  obtain ⟨g,hg,D,hD,hd,eg⟩ := a.property ⟨p x.val,x.property⟩
  obtain ⟨j,hj,J,hJ,hjO,hji,ej⟩ := hs x i hx
  refine ⟨fun y => g (p y) • j y, ?_, J ⊓ (Opens.map p).obj D, ⟨hJ,hD⟩,
    inf_le_left.trans hjO, inf_le_left.trans hji, ?_⟩
  · have hg' := hg.comp x.val (hp x.val)
    have hpair := (mdifferentiableAt_prod_module_iff (fun y => ((g ∘ p) y,j y))).2 ⟨hg',hj⟩
    have hc : DifferentiableAt ℂ (fun v : ℂ × V => v.1 • v.2) (g (p x.val),j x.val) :=
      differentiableAt_fst.smul differentiableAt_snd
    exact (mdifferentiableAt_iff_differentiableAt.mpr hc).comp x.val hpair
  · intro y
    have e₁ := eg ⟨p y.val,y.property.2⟩
    have e₂ := ej ⟨y.val,y.property.1⟩
    dsimp only at e₁ e₂ ⊢
    rw [e₁,e₂,map_smul]

/-- Pointwise multiplication by pullbacks of holomorphic base functions on a direct image. -/
def sectionModule (P : TangentSheaves.RegularSections F) (O : Opens S)
    (closed : ∀ (a : holomorphicScalars B O) (s : P.sections ((Opens.map p).obj O)),
      P.pred (U := (Opens.map p).obj O) (fun x => a.val ⟨p x.val,x.property⟩ • s.val x)) :
    Module (holomorphicScalars B O) (P.sections ((Opens.map p).obj O)) where
  smul a s := ⟨fun x => a.val ⟨p x.val,x.property⟩ • s.val x, closed a s⟩
  one_smul s := Subtype.ext (funext (fun x => one_smul ℂ (s.val x)))
  mul_smul a b s := Subtype.ext (funext (fun x => mul_smul (a.val _) (b.val _) (s.val x)))
  smul_zero a := Subtype.ext (funext (fun x => smul_zero (a.val ⟨p x.val,x.property⟩)))
  smul_add a s t := Subtype.ext (funext (fun x => smul_add (a.val _) (s.val x) (t.val x)))
  zero_smul s := Subtype.ext (funext (fun x => zero_smul ℂ (s.val x)))
  add_smul a b s := Subtype.ext (funext (fun x => add_smul (a.val _) (b.val _) (s.val x)))

end NonlinearHodge.PaperGeometry.HolomorphicFrames
