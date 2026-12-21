import NonlinearBKNMorphism.Analysis.ChernLu.ExtensionPrimitive

/-!
# The Dolbeault class of the tangent extension

A cycle is a closed smooth (0,1)-form on the total space, valued in
Hom(f*TS,ker Df). It is represented on all adapted projection charts,
which cover a holomorphic submersion by `projection_cover`.
The quotient uses global smooth vertical primitives.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.HomChart.Extension

open Complex Dolbeault
open scoped ContDiff Topology Manifold

universe u
set_option maxHeartbeats 400000

structure Cycle (E W V : Type u) {M X : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace X] [ChartedSpace W X] (f : X → M) where
  value : M → OpenPartialHomeomorph X (E × V) → E × V → E × V → E →L[ℂ] V
  smooth : ∀ {p : M} {a : OpenPartialHomeomorph X (E × V)}, Adapted W f p a → ∀ z ∈ a.target, ∀ r, ContDiffAt ℝ ∞ (fun y => value p a y r) z
  add : ∀ {p : M} {a : OpenPartialHomeomorph X (E × V)}, Adapted W f p a → ∀ z ∈ a.target, ∀ r s,
    value p a z (r+s) = value p a z r + value p a z s
  anti : ∀ {p : M} {a : OpenPartialHomeomorph X (E × V)}, Adapted W f p a → ∀ z ∈ a.target, ∀ c : ℂ, ∀ r,
    value p a z (c • r) = star c • value p a z r
  closed : ∀ {p : M} {a : OpenPartialHomeomorph X (E × V)}, Adapted W f p a → ∀ z ∈ a.target, ∀ r s,
    barD (fun y => value p a y s) z r = barD (fun y => value p a y r) z s
  change : ∀ {p q : M} {a b : OpenPartialHomeomorph X (E × V)}, Adapted W f p a → Adapted W f q b →
    ∀ t ∈ a.source, t ∈ b.source → ∀ r v,
    fderiv ℂ (b ∘ a.symm) (a t) (0,value p a (a t) r v) =
      (0,value q b (b t) (fderiv ℂ (b ∘ a.symm) (a t) r)
        (fderiv ℂ (chartAt E q ∘ (chartAt E p).symm) (a t).1 v))

variable {E W V M X : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace X] [ChartedSpace W X]
    {f : X → M} {H K : X → E →L[ℂ] W}

local notation "ProdChart" => OpenPartialHomeomorph X (E × V)
local notation "Z" => Cycle E W V f

instance : Zero (Cycle E W V f) where
  zero :=
    { value := fun _ _ _ _ => 0
      smooth := fun _ _ _ _ => contDiffAt_const
      add := fun _ _ _ _ _ => (zero_add _).symm
      anti := fun _ _ _ _ _ => (smul_zero _).symm
      closed := by intros; rw [barD_const,barD_const]
      change := by
        intro p q a b _ _ t _ _ r v
        change fderiv ℂ (b ∘ a.symm) (a t) 0 = 0
        exact map_zero _ }

def Vertical (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (f : X → M) (K : X → E →L[ℂ] W) : Prop :=
  (∀ t v, df (E := E) (W := W) f t (K t v) = 0) ∧
    OnProducts W f (liftTest (V := V) K)

private theorem coordinates_zero (p : M) (a : ProdChart) :
    coordinates (0 : X → E →L[ℂ] W) p a = 0 := by
  have h := coordinates_sub (H := (0 : X → E →L[ℂ] W)) (K := 0) p a
  rw [sub_zero] at h
  exact h.trans (funext fun _ => sub_self _)

private theorem form_zero (p : M) (a : ProdChart) (z r : E × V) :
    extensionForm (0 : X → E →L[ℂ] W) p a z r = 0 := by
  rw [extensionForm,coordinates_zero]
  exact barD_const _ _ _

private theorem vertical_zero : Vertical V f (0 : X → E →L[ℂ] W) := by
  refine ⟨fun _ _ => map_zero _,?_⟩
  intro p a _ _
  rw [liftTest,coordinates_zero]
  exact contDiffOn_const

theorem Vertical.sub (h : Vertical V f H) (k : Vertical V f K) : Vertical V f (H-K) := by
  constructor
  · intro t v
    change df (E := E) (W := W) f t (H t v - K t v) = 0
    rw [map_sub,h.1,k.1,sub_zero]
  intro p a ha hp
  rw [liftTest,coordinates_sub]
  exact (h.2 p a ha hp).sub (k.2 p a ha hp)

def Cohomologous (A B : Z) : Prop :=
  ∃ K : X → E →L[ℂ] W, Vertical V f K ∧
    ∀ p (a : ProdChart), Adapted W f p a → ∀ z ∈ a.target, ∀ r,
      A.value p a z r - B.value p a z r = extensionForm K p a z r

variable {A B C : Cycle E W V f}

theorem Cohomologous.refl (A : Z) : Cohomologous A A := by
  refine ⟨0,vertical_zero,?_⟩
  intro p a _ z _ r
  rw [sub_self,form_zero]

theorem Cohomologous.sub (h : Cohomologous A B) (k : Cohomologous C B) :
    Cohomologous A C := by
  obtain ⟨H,hH,h⟩ := h
  obtain ⟨K,hK,k⟩ := k
  refine ⟨H-K,hH.sub hK,?_⟩
  intro p a e z hz r
  unfold extensionForm
  rw [← e.difference hH.2 hK.2 hz,← h p a e z hz r,← k p a e z hz r]
  abel

theorem Cohomologous.symm (h : Cohomologous A B) : Cohomologous B A :=
  (refl B).sub h

theorem Cohomologous.trans (h : Cohomologous A B) (k : Cohomologous B C) :
    Cohomologous A C := h.sub k.symm

instance cycleSetoid : Setoid (Cycle E W V f) where
  r := Cohomologous
  iseqv := ⟨Cohomologous.refl,Cohomologous.symm,Cohomologous.trans⟩

def H1 (E W V : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [ChartedSpace E M] [ChartedSpace W X] (f : X → M) :=
  Quotient (cycleSetoid (E := E) (W := W) (V := V) (f := f))

def classOf (A : Z) : H1 E W V f := Quotient.mk _ A

instance : Zero (H1 E W V f) := ⟨classOf (0 : Z)⟩

theorem class_eq : classOf A = classOf B ↔ Cohomologous A B := by
  change Quotient.mk _ A = Quotient.mk _ B ↔ A ≈ B
  exact ⟨Quotient.exact,Quotient.sound⟩

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ V] [IsManifold 𝓘(ℂ,E) 1 M]
    (hf : MDifferentiable 𝓘(ℂ,W) 𝓘(ℂ,E) f)
    (hL : Split f H) (hH : OnProducts W f (liftTest (V := V) H))

/-- The cocycle furnished by a smooth right inverse of the differential. -/
def representative (hf : MDifferentiable 𝓘(ℂ,W) 𝓘(ℂ,E) f)
    (hL : Split f H) (hH : OnProducts W f (liftTest (V := V) H)) : Z where
  value := extensionForm H
  smooth e _ hz r := contDiffAt_barD (e.smooth hH hz) r
  add _ _ _ r s := barD_add_dir _ _ r s
  anti _ _ _ c r := extension_antilinear _ _ _ r c
  closed e _ hz r s := e.closed hH hz r s
  change e d _ ha hb r v := e.extension_change d hH hf hL ha hb r v

theorem class_independent (hK : Split f K) (hk : OnProducts W f (liftTest (V := V) K)) :
    classOf (representative hf hL hH) = classOf (representative hf hK hk) := by
  apply class_eq.mpr
  have hs : OnProducts W f (liftTest (V := V) (H-K)) := by
    intro p a ha hp
    rw [liftTest,coordinates_sub]
    exact (hH p a ha hp).sub (hk p a ha hp)
  exact ⟨H-K,⟨difference_vertical hL hK,hs⟩,fun _ _ e _ hz r => e.difference hH hk hz r⟩

theorem zero_iff_split :
    classOf (representative hf hL hH) = 0 ↔
      ∃ K : X → E →L[ℂ] W, Split f K ∧ OnProducts W f (holTest (V := V) K) := by
  rw [← exact_iff_holomorphic_split hL hH]
  change classOf _ = classOf (0 : Z) ↔ _
  rw [class_eq]
  constructor
  · rintro ⟨K,hK,h⟩
    refine ⟨K,hK.1,hK.2,?_⟩
    intro p a e z hz r
    have h₀ : extensionForm H p a z r - 0 = extensionForm K p a z r := h p a e z hz r
    rwa [sub_zero] at h₀
  rintro ⟨K,hk,hK,h⟩
  refine ⟨K,⟨hk,hK⟩,?_⟩
  intro p a e z hz r
  change extensionForm H p a z r - 0 = extensionForm K p a z r
  rw [sub_zero]
  exact h p a e z hz r

end NonlinearBKNMorphism.ChernLu.HomChart.Extension
