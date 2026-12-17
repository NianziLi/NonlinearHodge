import ComplexFiberBundle.Geometry.PeriodMaps.CechRestrictionNaturality
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Analysis.Complex.Basic

noncomputable section
open Filter Topology TensorProduct
open scoped Manifold TensorProduct
namespace ComplexFiberBundle.Geometry.PeriodMaps

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

universe u v w d h

variable {S : Type u} [TopologicalSpace S]
  {Y : Type d} [TopologicalSpace Y]
  (E : Type w) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (F : Type h) [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F Y]

/-- Germs of functions which are complex analytic on some neighborhood.
No condition is placed on the values of a representative away from it. -/
def analyticRing (s : S) : Subring (Germ (𝓝 s) ℂ) where
  carrier := {z | ∃ f : S → ℂ, (↑f : Germ (𝓝 s) ℂ) = z ∧
    ∀ᶠ x in 𝓝 s, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ⊤ f x}
  zero_mem' := ⟨fun _ => 0,rfl,Eventually.of_forall (fun _ => contMDiffAt_const)⟩
  one_mem' := ⟨fun _ => 1,rfl,Eventually.of_forall (fun _ => contMDiffAt_const)⟩
  add_mem' := by
    rintro _ _ ⟨f,rfl,hf⟩ ⟨g,rfl,hg⟩
    exact ⟨f+g,rfl,(hf.and hg).mono (fun _ h => h.1.add h.2)⟩
  mul_mem' := by
    rintro _ _ ⟨f,rfl,hf⟩ ⟨g,rfl,hg⟩
    exact ⟨f*g,rfl,(hf.and hg).mono (fun _ h => h.1.mul h.2)⟩
  neg_mem' := by
    rintro _ ⟨f,rfl,hf⟩
    refine ⟨-f,rfl,hf.mono ?_⟩
    intro x hx
    have hc : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ⊤ (fun _ : S => (-1 : ℂ)) x :=
      contMDiffAt_const
    have he : (fun _ : S => (-1 : ℂ)) * f = -f := by funext z; simp
    rw [← he]
    exact hc.mul hx

abbrev AnalyticStalk (s : S) := ↥(analyticRing E s)
def analyticGerms (s : S) (q : Germ (𝓝 s) ℂ) : Prop := q ∈ analyticRing E s

theorem analytic_local (s : S) : BaseGermsLocal s (analyticGerms E) := by
  intro f h
  obtain ⟨u,hu,ha⟩ := h
  have he := eventually_eventually_nhds.mpr (Germ.coe_eq.mp hu)
  exact (he.and (eventually_eventually_nhds.mpr ha)).mono
    (fun _ hs => ⟨u,Germ.coe_eq.mpr hs.1, hs.2⟩)

def analyticCoordinates (s : S) :
    GermCoordinates s (analyticGerms E) (AnalyticStalk E s) where
  write q := q.val
  inj := Subtype.val_injective
  allowed q := q.property
  onto q h := ⟨⟨q,h⟩,rfl⟩
  add_rep := by
    intro m n f g hf hg
    change (↑f : Germ (𝓝 s) ℂ) + ↑g = m.val + n.val
    rw [hf,hg]

instance stalk_torsionFree (s : S) : Module.IsTorsionFree ℤ (AnalyticStalk E s) where
  isSMulRegular := by
    intro r hr a b hab
    have hc : r • a.val = r • b.val := congrArg Subtype.val hab
    apply Subtype.ext
    revert hc
    refine Germ.inductionOn₂ a.val b.val ?_
    intro f g he
    apply Germ.coe_eq.mpr
    have eq : ∀ᶠ t in 𝓝 s, r • f t = r • g t := Germ.coe_eq.mp he
    exact eq.mono (fun _ h => smul_right_injective ℂ hr.ne_zero h)

theorem analytic_pull (g : Y → S) (hg : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ⊤ g) :
    PullsBaseGerms (analyticGerms E) (analyticGerms F) g (AddMonoidHom.id ℂ) := by
  intro t f h
  obtain ⟨u,hu,ha⟩ := h
  have ht : Tendsto g (𝓝 t) (𝓝 (g t)) := (hg t).continuousAt
  exact ⟨u ∘ g,Germ.coe_eq.mpr (ht.eventually (Germ.coe_eq.mp hu)),
    (ht.eventually ha).mono (fun y hy => hy.comp y (hg y))⟩

theorem analytic_int (S : Type u) [TopologicalSpace S] [ChartedSpace E S] :
    PullsBaseGerms integerGerms (analyticGerms E) (id : S → S)
      (Int.castRingHom ℂ).toAddMonoidHom := by
  intro t f h
  obtain ⟨n,hn⟩ := h
  exact ⟨fun _ => (n:ℂ), Germ.coe_eq.mpr ((Germ.coe_eq.mp hn).mono
    (fun _ e => congrArg (fun m : ℤ => (m : ℂ)) e)),
    Eventually.of_forall (fun _ => contMDiffAt_const)⟩

/-- Homomorphism on the holomorphic local rings given by composition.
This construction works also for maps which are not submersions. -/
def pullStalk (g : Y → S) (hg : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ⊤ g) (t : Y) :
    AnalyticStalk E (g t) →+* AnalyticStalk F t := by
  have ht : Tendsto g (𝓝 t) (𝓝 (g t)) := (hg t).continuousAt
  let φ : Germ (𝓝 (g t)) ℂ →+* Germ (𝓝 t) ℂ :=
    { toFun := fun z => z.compTendsto g ht
      map_one' := rfl
      map_zero' := rfl
      map_add' := fun a b => Germ.inductionOn₂ a b (fun _ _ => rfl)
      map_mul' := fun a b => Germ.inductionOn₂ a b (fun _ _ => rfl) }
  refine (φ.comp (analyticRing E (g t)).subtype).codRestrict (analyticRing F t) ?_
  intro x
  obtain ⟨f,hf⟩ := (analyticCoordinates E (g t)).representative x
  change φ x.val ∈ analyticRing F t
  change (↑f : Germ (𝓝 (g t)) ℂ) = x.val at hf
  rw [← hf]
  exact analytic_pull E F g hg t f (hf.symm ▸ x.property)

variable (C : Type v) [TopologicalSpace C] [CompactSpace C] [RegularSpace C]

abbrev integralComparison (s : S) :=
  productCechComparison C (integerGerms_local s) (integerCoordinates s)
abbrev holComparison (s : S) :=
  productCechComparison C (analytic_local E s) (analyticCoordinates E s)

/-- In stalk coordinates the sheaf inclusion n ↦ n·1 acts on every
Čech class by the corresponding homomorphism of coefficient rings. -/
theorem inclusion_comparison (s : S) (x : ProductCechHOne C s integerGerms) :
    holComparison E C s (productCechPull id continuous_id
      (Int.castRingHom ℂ).toAddMonoidHom (analytic_int E S) s x) =
      diagonalCoeffMap C (algebraMap ℤ (AnalyticStalk E s))
        (integralComparison C s x) := by
  apply productCechPull_comparison id continuous_id _ (analytic_int E S)
    s (integerGerms_local s) (analytic_local E s)
    (integerCoordinates s) (analyticCoordinates E s)
  intro n f hf
  change (↑(fun y => (f y : ℂ)) : Germ (𝓝 s) ℂ) =
    ((n : AnalyticStalk E s).val)
  rw [Subring.coe_intCast]
  exact Germ.coe_eq.mpr ((Germ.coe_eq.mp hf).mono
    (fun _ e => congrArg (fun m : ℤ => (m:ℂ)) e))

theorem analytic_pull_comparison
    (g : Y → S) (hg : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ⊤ g) (t : Y)
    (x : ProductCechHOne C (g t) (analyticGerms E)) :
    holComparison F C t (productCechPull g hg.continuous (AddMonoidHom.id ℂ)
        (analytic_pull E F g hg) t x) =
      diagonalCoeffMap C (pullStalk E F g hg t) (holComparison E C (g t) x) := by
  apply productCechPull_comparison g hg.continuous _ (analytic_pull E F g hg)
    t (analytic_local E (g t)) (analytic_local F t)
    (analyticCoordinates E (g t)) (analyticCoordinates F t)
  intro m f hf
  have ht : Tendsto g (𝓝 t) (𝓝 (g t)) := (hg t).continuousAt
  exact congrArg (fun q : Germ (𝓝 (g t)) ℂ => q.compTendsto g ht) hf

end ComplexFiberBundle.Geometry.PeriodMaps
end
