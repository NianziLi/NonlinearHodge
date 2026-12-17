import ComplexFiberBundle.Geometry.HodgeVariation.GaugeReading

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {P Q S G E F ι ν Z κ η : Type*}
  [TopologicalSpace P] [TopologicalSpace Q]
  [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {A : Atlas P E S G ι} {B : Atlas Q F S G ν}
  {u : FixedTensor ι E Z} {v : FixedTensor ν F Z} {e : P ≃ₜ Q}

variable {L : LieCharts G} {a b : Connection L S} {R : Set P}
    {H : Charts G Z η} {k : η} {adjoint : Z → Z} {K : Subgroup G}

/-- Coordinate change of a pointwise frame. -/
def Frame.change (F : Frame A) (g : S → G) : Frame A where
  value x := A.R (g x)⁻¹ (F.value x)
  base x := F.fiber _ _
  one x := by rw [F.mul,mul_one]
  mul x r t := by rw [F.mul,F.mul,F.mul,mul_assoc]
  free x := by
    intro r t h
    dsimp only at h
    rw [F.mul,F.mul] at h
    exact mul_left_cancel (F.free _ h)

theorem Interprets.change {F : Frame A} (h : Interprets A u R H k adjoint a F)
    {g : S → G} (hg : ∀ x, ∀ᶠ y in 𝓝 x, g y * a.val x y = b.val x y * g x) :
    Interprets A u R H k adjoint b (F.change g) := by
  intro s x r hs hp
  change s x = A.R r (A.R (g x)⁻¹ (F.value x)) at hs
  rw [F.mul] at hs
  rw [h s x _ hs hp]
  apply eventually_congr
  filter_upwards [hg x] with y hy
  have ht : (g y)⁻¹ * b.val x y = a.val x y * (g x)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul,← mul_assoc,hy,mul_assoc,mul_inv_cancel,mul_one]
  change (s y = _) ↔ s y = A.R (b.val x y * r) (A.R (g y)⁻¹ (F.value y))
  rw [F.mul,← mul_assoc (g y)⁻¹,ht,mul_assoc]

theorem ReadsFlat.change (h : ReadsFlat A u H k adjoint K a) (hg : Gauge L S a b) :
    ReadsFlat A u H k adjoint K b := by
  obtain ⟨g,hg⟩ := hg
  obtain ⟨R,hR,F,hF⟩ := h
  exact ⟨_,hR,_,hF.change hg⟩

/-- Descent to the germ quotient of irreducible flat connections. -/
def ClassReading (A : Atlas P E S G ι) (u : FixedTensor ι E Z)
    (H : Charts G Z η) (k : η) (adjoint : Z → Z) (K : Subgroup G) (L : LieCharts G) :
    FlatClass L S → Prop :=
  Quot.lift (ReadsFlat A u H k adjoint K) (by
    intro a b h
    apply propext
    refine ⟨fun ha => ha.change h,fun hb => hb.change ?_⟩
    obtain ⟨g,hg⟩ := h
    refine ⟨fun x => (g x)⁻¹,?_⟩
    intro x
    filter_upwards [hg x] with y hy
    rw [inv_mul_eq_iff_eq_mul,← mul_assoc,hy,mul_assoc,mul_inv_cancel,mul_one])

theorem gauge.class_iff (hg : gauge A B u v) (q : FlatClass L S) :
    ClassReading A u H k adjoint K L q ↔ ClassReading B v H k adjoint K L q :=
  Quot.inductionOn q fun a => hg.reading_iff H k adjoint K L a

theorem marked_class_iff {T : Type*} [TopologicalSpace T] (m : T ≃ₜ S) (q : FlatClass L S) :
    ClassReading (markedPullbackAtlas m A) u H k adjoint K L (pullClass L m q) ↔
    ClassReading A u H k adjoint K L q :=
  Quot.inductionOn q fun a => marked_reading_iff m A u H k adjoint K L a

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom
end
