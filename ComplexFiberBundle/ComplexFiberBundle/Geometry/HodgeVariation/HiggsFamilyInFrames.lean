import ComplexFiberBundle.Geometry.HodgeVariation.MarkedHiggsStability
import ComplexFiberBundle.Geometry.HodgeVariation.AnalyticFamilyMap

noncomputable section

open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
namespace Marked

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {G E Z ι κ η : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- A genuine holomorphic local section of the principal bundle on one
fiber. Its pulled-back basic Higgs form has coefficient h in dz. -/
def inFrame {X V : Type*} [TopologicalSpace X] [TopologicalSpace V]
    (A : Atlas V E X G ι) (c : OpenPartialHomeomorph X ℂ)
    (u : FixedTensor ι E Z) (σ : ℂ → V) (z : ℂ) (h : Z) : Prop :=
  z ∈ c.target ∧ A.π (σ z) = c.symm z ∧ ContinuousAt σ z ∧
  ∀ j, σ z ∈ (A.c j).source →
    let s := (A.c j) ∘ σ
    DifferentiableAt ℝ s z ∧ ∀ v : ℂ,
      fderiv ℝ s z (Complex.I*v) = u.J j (s z) (fderiv ℝ s z v) ∧
      u.Φ j (s z) (fderiv ℝ s z v) = v • h

omit [Group G] [TopologicalSpace G] in
theorem inFrame_pull {X Y V : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace V] (a : Y ≃ₜ X)
    (A : Atlas V E X G ι) (c : κ → OpenPartialHomeomorph X ℂ) (i : κ)
    (u : FixedTensor ι E Z) (σ : ℂ → V) (z : ℂ) (h : Z) :
    inFrame (markedPullbackAtlas a A) (markedCurveCharts a c i) u σ z h ↔
      inFrame A (c i) u σ z h := by
  have he : (markedPullbackAtlas a A).π (σ z) = (markedCurveCharts a c i).symm z ↔
      A.π (σ z) = (c i).symm z := a.symm.injective.eq_iff
  simp only [inFrame,markedCurveCharts_target,he]
  rfl

abbrev Loc (D : Parameter) := ℂ × D.Pts

/-- Germ on an open part of the curve over a reduced analytic parameter.
Extension is required in both the curve and parameter variables. -/
def jointAt {D : Parameter} (v : Loc D → Z) (x : Loc D) : Prop :=
  ∃ f : ℂ × Coord D.dim → Z,
    (∀ᶠ y in 𝓝 (x.1,x.2.val), DifferentiableAt ℂ f y) ∧
    ∀ᶠ y in 𝓝 x, v y = f (y.1,y.2.val)

def jointGroupAt {D : Parameter} (H : Charts G Z η) (v : Loc D → G) (x : Loc D) : Prop :=
  ContinuousAt v x ∧ ∀ j, v x ∈ (H.c j).source → jointAt (D := D) (H.c j ∘ v) x

/-- The domain around (z,t) is in the relative coordinates numbered i.
The total space on a slice is identified with its smooth model, but these
identifications need not depend holomorphically on the parameter. -/
structure Frames (D : Parameter) (V : D.Pts → Type*) (κ Z : Type*) where
  domain : κ → Loc D → Set (Loc D)
  lift : κ → Loc D → ∀ t : D.Pts, ℂ → V t
  coeff : κ → Loc D → Loc D → Z

variable {D : Parameter} {X Y V : D.Pts → Type*}
  [∀ t, TopologicalSpace (X t)] [∀ t, TopologicalSpace (Y t)] [∀ t, TopologicalSpace (V t)]

def transition (c : ∀ t, κ → OpenPartialHomeomorph (X t) ℂ) (i j : κ)
    (w : Loc D) : Loc D := ((c w.2 j) ((c w.2 i).symm w.1),w.2)

def meets (c : ∀ t, κ → OpenPartialHomeomorph (X t) ℂ) (i j : κ)
    (w : Loc D) : Prop := (c w.2 i).symm w.1 ∈ (c w.2 j).source

/-- Analytic families of Higgs pairs in local trivializations. On the
overlap, changes of frame are holomorphic jointly. The cocycle law is
automatic by freeness on each torsor. The coefficients are the actual
relative Higgs forms on those same frames, not separate formal data. -/
def familyIn (A : ∀ t, Atlas (V t) E (X t) G ι)
    (c : ∀ t, κ → OpenPartialHomeomorph (X t) ℂ) (H : Charts G Z η)
    (u : D.Pts → FixedTensor ι E Z) (F : Frames D V κ Z) : Prop :=
  (∀ i x, IsOpen (F.domain i x) ∧
    (x.1 ∈ (c x.2 i).target → x ∈ F.domain i x)) ∧
  (∀ i x, ∀ w ∈ F.domain i x,
    inFrame (A w.2) (c w.2 i) (u w.2) (F.lift i x w.2) w.1 (F.coeff i x w) ∧
    jointAt (D := D) (F.coeff i x) w) ∧
  ∀ i x j y w, w ∈ F.domain i x → meets c i j w → transition c i j w ∈ F.domain j y →
    ∃ g : Loc D → G, jointGroupAt (D := D) H g w ∧
      ∀ᶠ p in 𝓝 w,
        F.lift j y p.2 (transition c i j p).1 = (A p.2).R (g p) (F.lift i x p.2 p.1)

omit [Group G] in
theorem familyIn_pull (a : ∀ t, Y t ≃ₜ X t)
    (A : ∀ t, Atlas (V t) E (X t) G ι)
    (c : ∀ t, κ → OpenPartialHomeomorph (X t) ℂ) (H : Charts G Z η)
    (u : D.Pts → FixedTensor ι E Z) (F : Frames D V κ Z) :
    familyIn (D := D) (fun t => markedPullbackAtlas (a t) (A t))
      (fun t => markedCurveCharts (a t) (c t)) H u F ↔ familyIn A c H u F := by
  have he (i j : κ) (w : Loc D) :
      transition (D := D) (fun t => markedCurveCharts (a t) (c t)) i j w =
        transition c i j w := by
    change ((c w.2 j) (a w.2 ((a w.2).symm ((c w.2 i).symm w.1))),w.2) = _
    rw [(a w.2).apply_symm_apply]
    rfl
  have hm (i j : κ) (w : Loc D) :
      meets (D := D) (fun t => markedCurveCharts (a t) (c t)) i j w ↔ meets c i j w := by
    change (a w.2).symm ((c w.2 i).symm w.1) ∈ univ ∧
      a w.2 ((a w.2).symm ((c w.2 i).symm w.1)) ∈ (c w.2 j).source ↔ _
    simp only [mem_univ,true_and,(a w.2).apply_symm_apply]
    rfl
  simp only [familyIn,markedCurveCharts_target,inFrame_pull,hm,he]
  rfl

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Classification of a family means that it has local holomorphic
frames with the stated transition functions, and that its restrictions
are the specified gauge classes. -/
def represents (A : ∀ t, Atlas (V t) E (X t) G ι)
    (c : ∀ t, κ → OpenPartialHomeomorph (X t) ℂ) (H : Charts G Z η) (e : η)
    (q : ∀ t, stableClasses (A t) (c t) H e F) : Prop :=
  ∃ (u : ∀ t, Subtype (stablePair (A t) (c t) H e F)),
    (∀ t, Quot.mk _ (u t) = q t) ∧
      ∃ f : Frames D V κ Z, familyIn A c H (fun t => (u t).val) f

theorem represents_pull (a : ∀ t, Y t ≃ₜ X t)
    (A : ∀ t, Atlas (V t) E (X t) G ι)
    (c : ∀ t, κ → OpenPartialHomeomorph (X t) ℂ) (H : Charts G Z η) (e : η)
    (q : ∀ t, stableClasses (A t) (c t) H e F) :
    represents (D := D) F (fun t => markedPullbackAtlas (a t) (A t))
      (fun t => markedCurveCharts (a t) (c t)) H e
      (fun t => markedClassEquiv (a t) (A t) (c t) H e F (q t)) ↔
    represents (D := D) F A c H e q := by
  constructor
  · rintro ⟨u,h,f,hf⟩
    refine ⟨fun t => ⟨(u t).val,(markedPair (a t) (A t) (c t) H e F _).mp (u t).property⟩,
      ?_,f,(familyIn_pull a A c H _ f).mp hf⟩
    intro t
    exact (markedClassEquiv (a t) (A t) (c t) H e F).injective (h t)
  · rintro ⟨u,h,f,hf⟩
    refine ⟨fun t => ⟨(u t).val,(markedPair (a t) (A t) (c t) H e F _).mpr (u t).property⟩,
      ?_,f,(familyIn_pull a A c H _ f).mpr hf⟩
    intro t
    exact congrArg (markedClassEquiv (a t) (A t) (c t) H e F) (h t)

theorem represents_push (a : ∀ t, Y t ≃ₜ X t)
    (A : ∀ t, Atlas (V t) E (X t) G ι)
    (c : ∀ t, κ → OpenPartialHomeomorph (X t) ℂ) (H : Charts G Z η) (e : η)
    (q : ∀ t, stableClasses (markedPullbackAtlas (a t) (A t))
      (markedCurveCharts (a t) (c t)) H e F) :
    represents (D := D) F A c H e
      (fun t => (markedClassEquiv (a t) (A t) (c t) H e F).symm (q t)) ↔
    represents (D := D) F (fun t => markedPullbackAtlas (a t) (A t))
      (fun t => markedCurveCharts (a t) (c t)) H e q := by
  rw [← represents_pull F a A c H e]
  simp only [Equiv.apply_symm_apply]

end Marked
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
