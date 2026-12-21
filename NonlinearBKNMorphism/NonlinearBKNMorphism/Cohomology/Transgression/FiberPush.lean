import NonlinearBKNMorphism.Cohomology.Transgression.FiberTransfer
import NonlinearBKNMorphism.Cohomology.Transgression.FiberBlock
import NonlinearBKNMorphism.Cohomology.Transgression.FiberAlternatingChange

/-!
# Geometric fiber integration and independence of charts

For a differential form of degree 2k+l, integrate its coefficient
on l horizontal arguments followed by a complete vertical frame.
This gives the transformation rule of an l-form in the base chart.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.SubmersionAtlas

open MeasureTheory Filter Set Coupling.Global
open scoped Topology ContDiff Manifold

variable {B V X S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [TopologicalSpace S]
    [MeasurableSpace B] [MeasurableSpace V] [MeasurableSpace X]
    {μ μ' : Measure X} {τ τ' : Measure B} {ν : Measure V} {f : X → S}
    {q : OpenPartialHomeomorph S B}
    (P : SubmersionAtlas μ τ ν f q)
    [FiniteDimensional ℝ B] [FiniteDimensional ℝ V]
    {k : ℕ} (e : Module.Basis (Fin (2*k)) ℝ V)
    (O α : Subfibrations.TwoForm (B × V) X)
    {l : ℕ} (γ : X → (B × V) [⋀^Fin (2*k+l)]→L[ℝ] ℝ)
    (a : Fin l → B)

def inProduct {m : ℕ} (γ : X → (B × V) [⋀^Fin m]→L[ℝ] ℝ)
    (i : Fin P.count) (t : B × V) :=
  (γ ((P.patch i).chart.symm t)).compContinuousLinearMap
    (D (B × V) (B × V) (P.patch i).chart.symm t)

def RegularForm {m : ℕ} (γ : X → (B × V) [⋀^Fin m]→L[ℝ] ℝ) : Prop :=
  ∀ i t, t ∈ (P.patch i).chart.target → ContDiffAt ℝ ∞ (P.inProduct γ i) t

def formCoeff (i : Fin P.count) (t : B × V) :=
  P.orientation e O i t * relativeEval e a (P.inProduct γ i t)

def pushForm := P.fiberIntegral (P.formCoeff e O γ a)

def powerField (α : Subfibrations.TwoForm (B × V) X) (m : ℕ) (x : X) :=
  exteriorPower m (val α x)

theorem powerField_inProduct (m : ℕ) (i : Fin P.count) :
    P.inProduct (powerField α m) i = powerPlot α m (P.patch i).chart.symm := by
  funext t
  exact (exteriorPower_comp _ _ _).symm

theorem regular_powerField (hα : Subfibrations.SmoothTwo α) (m : ℕ) :
    P.RegularForm (powerField α m) := by
  intro i t ht
  rw [powerField_inProduct]
  exact (contDiffOn_powerPlot hα m (P.patch i).chart.open_target (P.inverse i)).contDiffAt
    ((P.patch i).chart.open_target.mem_nhds ht)

theorem fiberVolume_eq :
    P.fiberVolume e O α = P.pushForm e O (powerField α k) (fun i : Fin 0 => i.elim0) := by
  unfold fiberVolume pushForm
  congr 1
  funext i t
  unfold volumeCoeff formCoeff
  rw [powerField_inProduct]
  rfl

theorem fiberPair_eq (u v y : B) :
    P.fiberPair e O α u v y =
      P.pushForm e O (powerField α (k+1)) ![u,v] y / ((k:ℝ)+1) := by
  unfold fiberPair pushForm
  have he : P.pairCoeff e O α u v = P.formCoeff e O (powerField α (k+1)) ![u,v] := by
    funext i t
    unfold pairCoeff formCoeff
    rw [powerField_inProduct]
    rfl
  rw [he]

variable {P e O γ}

theorem Orients.form_regular (ho : P.Orients e O) (hg : P.RegularForm γ) :
    P.RegularCoeff (P.formCoeff e O γ a) := by
  intro i t ht hy
  apply (ho.regular i t ht hy).mul
  exact (ContinuousAlternatingMap.apply ℝ (B × V) ℝ
    (slots (fun j => (0,e j)) (fun j => (a j,0)))).contDiff.contDiffAt.comp t (hg i t ht)

variable [BorelSpace V] [ν.IsAddHaarMeasure]

theorem Orients.pushForm_smooth (ho : P.Orients e O) (hg : P.RegularForm γ) :
    ContDiffOn ℝ ∞ (P.pushForm e O γ a) q.target :=
  (ho.form_regular a hg).smooth

variable {r : OpenPartialHomeomorph S B} {Q : SubmersionAtlas μ' τ' ν f r}
    {s : S} (hs : s ∈ q.source)
    (ha : DifferentiableAt ℝ (r ∘ q.symm) (q s))

include hs

omit [BorelSpace V] [ν.IsAddHaarMeasure] [FiniteDimensional ℝ V] [FiniteDimensional ℝ B] in
theorem inProduct_change {m : ℕ} (γ : X → (B × V) [⋀^Fin m]→L[ℝ] ℝ)
    {i : Fin P.count} {j : Fin Q.count} {z : V} (hz : z ∈ P.overlap Q i j (q s)) :
    P.inProduct γ i (q s,z) =
      (Q.inProduct γ j (r s,P.verticalChange Q i j (q s) z)).compContinuousLinearMap
        (fderiv ℝ (P.changeMap Q i j) (q s,z)) := by
  unfold inProduct
  rw [verticalChange_symm hs hz, inverse_changeMap_D hs hz]
  rfl

include ha

omit [BorelSpace V] [ν.IsAddHaarMeasure] in
theorem formCoeff_change (e : Module.Basis (Fin (2*k)) ℝ V)
    (O : Subfibrations.TwoForm (B × V) X)
    (γ : X → (B × V) [⋀^Fin (2*k+l)]→L[ℝ] ℝ)
    (b : Fin l → B) (hab : ∀ i, fderiv ℝ (r ∘ q.symm) (q s) (a i) = b i)
    {i : Fin P.count} {j : Fin Q.count} {z : V} (hz : z ∈ P.overlap Q i j (q s)) :
    P.formCoeff e O γ a i (q s,z) =
      |(fderiv ℝ (P.verticalChange Q i j (q s)) z).det| *
        Q.formCoeff e O γ b j (r s,P.verticalChange Q i j (q s) z) := by
  unfold formCoeff orientation verticalCoeff
  rw [← powerField_inProduct, ← powerField_inProduct, inProduct_change hs _ hz,
    inProduct_change hs γ hz]
  exact oriented_relativeEval_comp e _ _ (changeMap_vertical hs hz ha) a b
    (fun t => (changeMap_base hs hz ha _).trans (hab t)) _ _


/-- Any two relative atlases give the same pushforward after the
ordinary change of base covectors. -/
theorem pushForm_change (hr : s ∈ r.source)
    (ho : Q.Orients e O) (hg : Q.RegularForm γ)
    (b : Fin l → B) (hab : ∀ i, fderiv ℝ (r ∘ q.symm) (q s) (a i) = b i)
    (P : SubmersionAtlas μ τ ν f q) :
    Q.pushForm e O γ b (r s) = P.pushForm e O γ a (q s) := by
  have hm := (ho.form_regular b hg).localize
  have ht := integrate_change hs hr P (Q.localize_supported _) hm
  refine ht.trans ?_
  unfold pushForm fiberIntegral integrate slice
  refine Finset.sum_congr rfl fun i _ => ?_
  apply integral_congr_ae
  filter_upwards with z
  conv_rhs => unfold localize
  by_cases hz : (q s,z) ∈ (P.patch i).chart.target
  · let x := (P.patch i).chart.symm (q s,z)
    have he : f x = s := (P.inverse_projects i hz (q.map_source hs)).trans (q.left_inv hs)
    have h (j : Fin Q.count) :
        P.transferCoeff Q i j (Q.localize (Q.formCoeff e O γ b) j) s z =
        Q.weight j x * P.formCoeff e O γ a i (q s,z) := by
      by_cases hx : x ∈ (Q.patch j).chart.source
      · have hu : z ∈ P.overlap Q i j (q s) := ⟨hz,hx⟩
        have hw := Q.cutoff_eq j x hx
        rw [show (Q.patch j).chart x = _ from chart_verticalChange hs hu] at hw
        unfold transferCoeff
        rw [indicator_of_mem hu, localize, hw, formCoeff_change a hs ha e O γ b hab hu,
          mul_left_comm]
      · have hu : z ∉ P.overlap Q i j (q s) := fun h' => hx h'.2
        have hw : Q.weight j x = 0 := by
          by_contra hn
          exact hx (Q.support j (subset_tsupport _ hn))
        rw [hw,zero_mul,transferCoeff,indicator_of_notMem hu]
    simp_rw [h]
    rw [← Finset.sum_mul,Q.partition x (by rwa [he]),one_mul]
  · have hn : P.cutoff i (q s,z) = 0 := by
      by_contra hn
      exact hz ((P.cutoff_supported i).2 (subset_tsupport _ hn))
    rw [hn,zero_mul,zero_mul]

end NonlinearBKNMorphism.Bochner.SubmersionAtlas

