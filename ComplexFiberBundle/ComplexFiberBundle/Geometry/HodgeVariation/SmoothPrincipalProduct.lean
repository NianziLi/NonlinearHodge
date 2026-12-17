import ComplexFiberBundle.Geometry.HodgeVariation.JointGroupProduct
import ComplexFiberBundle.Geometry.HodgeVariation.JointProductGauge
import ComplexFiberBundle.Geometry.HodgeVariation.JointHolomorphicFrames

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes
open Marked
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {S G E Z κ η ι α F : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {T : Parameter} {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    {V : T.Pts → Type*} [∀ t, TopologicalSpace (V t)]
    {A : ∀ t, Atlas (V t) E S G ι} {c : T.Pts → α → OpenPartialHomeomorph S ℂ}
    {u : T.Pts → FixedTensor ι E Z} {fr : Marked.Frames T V α Z}

def actualFrame (c : T.Pts → α → OpenPartialHomeomorph S ℂ)
    (fr : Marked.Frames T V α Z) (J : S → α) (z : S → Marked.Loc T)
    (i : S) (p : S × T.Pts) : V p.2 :=
  fr.lift (J i) (z i) p.2 (c p.2 (J i) p.1)

def actualCoefficient (c : T.Pts → α → OpenPartialHomeomorph S ℂ)
    (fr : Marked.Frames T V α Z) (J : S → α) (z : S → Marked.Loc T)
    (i : S) (p : S × T.Pts) : Z :=
  fr.coeff (J i) (z i) (c p.2 (J i) p.1,p.2)

def coefficientSmoothAt (D : Charts S (Fin 2 → ℝ) κ)
    (v : S × T.Pts → Z) (p : S × T.Pts) : Prop :=
  ∀ j, p.1 ∈ (D.c j).source → ∃ f : (Fin 2 → ℝ) × Coord T.dim → Z,
    ContDiffAt ℝ ∞ f (D.c j p.1,p.2.val) ∧
      ∀ᶠ q in 𝓝 p, v q = f (D.c j q.1,q.2.val)

variable [FiniteDimensional ℂ Z]

omit [Group G] [TopologicalSpace G] [∀ t, TopologicalSpace (V t)] in
theorem coefficient_smooth {J : S → α} {z : S → Marked.Loc T} {i : S} {p : S × T.Pts}
    (hc : Marking T D c) (hs : ChartsJoint T D c)
    (hi : p.1 ∈ (c p.2 (J i)).source)
    (hv : jointAt (D := T) (fr.coeff (J i) (z i)) (c p.2 (J i) p.1,p.2)) :
    coefficientSmoothAt (T := T) D (actualCoefficient (T := T) c fr J z i) p := by
  let : CompleteSpace Z := FiniteDimensional.completeSpace ℂ Z
  intro j hj
  obtain ⟨g,hg,eg⟩ := hs _ p j hi hj
  obtain ⟨f,hf,ef⟩ := hv
  let k := fun v : (Fin 2 → ℝ) × Coord T.dim => (g v,v.2)
  have hk : ContDiffAt ℝ ∞ k (D.c j p.1,p.2.val) := hg.prodMk contDiffAt_snd
  have hm : ContDiffAt ℝ ∞ f (k (D.c j p.1,p.2.val)) := by
    dsimp only [k]
    rw [← eg.self_of_nhds]
    exact contDiffAt_of_eventually_differentiableAt hf
  refine ⟨f ∘ k,hm.comp _ hk,?_⟩
  have hl : ContinuousAt (fun q : S × T.Pts => (c q.2 (J i) q.1,q.2)) p :=
    (hc.cont _ p hi).prodMk_nhds continuousAt_snd
  filter_upwards [hl.eventually ef,eg] with q hq eq
  change fr.coeff (J i) (z i) (c q.2 (J i) q.1,q.2) = f (g (D.c j q.1,q.2.val),q.2.val)
  rw [← eq]
  exact hq

/-- In a product, the usual local smooth frames on the central bundle
are the restrictions of the selected local holomorphic frames at t₀.
Jointly smooth coordinates are required for the full multiplication
maps (x,t,g) ↦ K(x,t)g and (x,t,g) ↦ K(x,t)⁻¹g. -/
def HasSmoothProduct (h : ∀ t, Principal (A t) D H)
    (c : T.Pts → α → OpenPartialHomeomorph S ℂ)
    (fr : Marked.Frames T V α Z) (t₀ : T.Pts) : Prop :=
  ∃ (B : Family (fun t => ofPrincipal (h t)) t₀) (J : S → α) (z : S → Marked.Loc T)
    (R : ProductGauge (fun t : T.Pts => t.val) h B (actualFrame (T := T) c fr J z)),
    B.JointChanges (fun t : T.Pts => t.val) ∧
    (∀ i p, p ∈ B.U i → p.1 ∈ (c p.2 (J i)).source ∧
      (c p.2 (J i) p.1,p.2) ∈ fr.domain (J i) (z i) ∧
      B.frame i p = (patch (h p.2) p.1).ρ (actualFrame (T := T) c fr J z i p) ∧
      coefficientSmoothAt (T := T) D (actualCoefficient (T := T) c fr J z i) p) ∧
    ∀ i p, p.2 ∈ R.N → p ∈ B.U i → (p.1,t₀) ∈ B.U i →
      JointActionAt D H (fun t : T.Pts => t.val) (R.c i) p ∧
      JointActionAt D H (fun t : T.Pts => t.val) (fun q => (R.c i q)⁻¹) p

variable [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [IsTopologicalGroup G] [T2Space S] [CompactSpace S]

theorem smooth_product_of_frames (hg : ComplexSemisimple H e)
    (h : ∀ t, Principal (A t) D H) (hp : ∀ t, fixedPair (A t) H e F (u t))
    (hf : Marked.familyIn (D := T) (X := fun _ => S) A c H u fr)
    (hc : Marking T D c) (hs : ChartsJoint T D c) (t₀ : T.Pts) :
    HasSmoothProduct h c fr t₀ := by
  obtain ⟨B,J,z,hj,hB⟩ := joint_family_of_frames h hp hf hc hs t₀
  let σ := actualFrame (T := T) c fr J z
  have hσ (i : S) (p : S × T.Pts) (hi : p ∈ B.U i) :
      (A p.2).π (σ i p) = p.1 ∧ B.frame i p = (patch (h p.2) p.1).ρ (σ i p) := by
    obtain ⟨h₁,h₂,h₃⟩ := hB i p hi
    exact ⟨(hf.2.1 (J i) (z i) _ h₂).1.2.1.trans ((c p.2 (J i)).left_inv h₁),h₃⟩
  obtain ⟨R⟩ := product_gauge hg (fun t : T.Pts => t.val) h B hj σ hσ
  refine ⟨B,J,z,R,hj,?_,?_⟩
  · intro i p hi
    obtain ⟨h₁,h₂,h₃⟩ := hB i p hi
    exact ⟨h₁,h₂,h₃,coefficient_smooth hc hs h₁ (hf.2.1 (J i) (z i) _ h₂).2⟩
  intro i p ht hi hi'
  obtain ⟨a,b⟩ := R.coefficients i p ht hi hi'
  exact ⟨JointAt.action hg a,JointAt.action hg b⟩

/-- The product is constructed from a classifying family of genuine
stable principal Higgs pairs, without choosing a global family on the
coarse moduli space. The parameter may be a reduced analytic locus. -/
theorem smoothPrincipalProduct (hg : ComplexSemisimple H e)
    (h : ∀ t, Principal (A t) D H) (hc : Marking T D c) (hs : ChartsJoint T D c)
    {q : ∀ t, stableClasses (A t) (c t) H e F}
    (hq : represents (D := T) (X := fun _ => S) F A c H e q) :
    ∃ (v : ∀ t, Subtype (stablePair (A t) (c t) H e F)) (fr : Frames T V α Z),
      (∀ t, Quot.mk _ (v t) = q t) ∧
      familyIn (D := T) (X := fun _ => S) A c H (fun t => (v t).val) fr ∧
      ∀ t₀ : T.Pts, HasSmoothProduct h c fr t₀ := by
  obtain ⟨v,hv,fr,hf⟩ := hq
  exact ⟨v,fr,hv,hf,smooth_product_of_frames hg h (fun t => (v t).property.1) hf hc hs⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes
end
