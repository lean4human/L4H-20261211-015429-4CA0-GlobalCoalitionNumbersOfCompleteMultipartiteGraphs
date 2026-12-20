import Target

private def isStarCovered {k : ℕ} (R : Fin k → Fin k → Prop) (S : Finset (Fin k)) : Prop :=
  ∃ (C L : Finset (Fin k)) (parent : Fin k → Fin k),
    Disjoint C L ∧ C ∪ L = S ∧
    (∀ c ∈ C, ∃ l ∈ L, parent l = c) ∧
    (∀ l ∈ L, parent l ∈ C ∧ R l (parent l))

private lemma star_forest_of_no_isolated {k : ℕ} (R : Fin k → Fin k → Prop)
    (hsym : ∀ a b, R a b → R b a) (hirr : ∀ a, ¬ R a a)
    (hdeg : ∀ a : Fin k, ∃ b : Fin k, R a b) :
    ∃ (C : Finset (Fin k)) (parent : Fin k → Fin k),
      (∀ c ∈ C, ∃ l ∈ Cᶜ, parent l = c) ∧
      (∀ l ∈ Cᶜ, parent l ∈ C ∧ R l (parent l)) := by
  classical
  let valid : Finset (Finset (Fin k)) := Finset.univ.filter (isStarCovered R)
  have hempty : (∅ : Finset (Fin k)) ∈ valid := by
    simp only [valid, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨∅, ∅, id, Finset.disjoint_empty_left _, Finset.empty_union _, by simp, by simp⟩
  obtain ⟨S, hSmem, hSmax⟩ := Finset.exists_max_image valid Finset.card ⟨∅, hempty⟩
  have hScov : isStarCovered R S := (Finset.mem_filter.mp hSmem).2
  rcases hScov with ⟨C, L, parent, hdisj, hunion, hC, hL⟩
  have hSuniv : S = Finset.univ := by
    by_contra hne
    have hex : ∃ u : Fin k, u ∉ S := by
      by_contra hall
      push Not at hall
      exact hne (Finset.eq_univ_iff_forall.mpr hall)
    rcases hex with ⟨u, huS⟩
    rcases hdeg u with ⟨v, huv⟩
    have hvu_ne : v ≠ u := fun h => hirr u (h ▸ huv)
    have hcard_lt : ∀ S' : Finset (Fin k), isStarCovered R S' → S'.card ≤ S.card :=
      fun S' hS' => hSmax S' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'⟩)
    by_cases hvS : v ∈ S
    · rw [← hunion, Finset.mem_union] at hvS
      rcases hvS with hvC | hvL
      · have hS' : isStarCovered R (insert u S) := by
          refine ⟨C, insert u L, Function.update parent u v, ?_, ?_, ?_, ?_⟩
          · rw [Finset.disjoint_insert_right]
            exact ⟨fun huC => huS (hunion ▸ Finset.mem_union_left L huC), hdisj⟩
          · rw [Finset.union_insert, hunion]
          · intro c hc
            rcases hC c hc with ⟨l, hlL, hpl⟩
            have hlu : l ≠ u := fun h => huS (hunion ▸ Finset.mem_union_right C (h ▸ hlL))
            exact ⟨l, Finset.mem_insert_of_mem hlL, by rw [Function.update_of_ne hlu, hpl]⟩
          · intro l hl
            rcases Finset.mem_insert.mp hl with rfl | hlL
            · simp only [Function.update_self]
              exact ⟨hvC, huv⟩
            · have hlu : l ≠ u := fun h => huS (hunion ▸ Finset.mem_union_right C (h ▸ hlL))
              rw [Function.update_of_ne hlu]
              exact hL l hlL
        have hle := hcard_lt _ hS'
        rw [Finset.card_insert_of_notMem huS] at hle
        omega
      · have hvc := hL v hvL
        set c := parent v
        by_cases hother : ∃ w ∈ L, w ≠ v ∧ parent w = c
        · rcases hother with ⟨w, hwL, hwv, hpw⟩
          have hvC : v ∉ C := Finset.disjoint_right.mp hdisj hvL
          have huC : u ∉ C := fun h => huS (hunion ▸ Finset.mem_union_left L h)
          have huL : u ∉ L := fun h => huS (hunion ▸ Finset.mem_union_right C h)
          have hS' : isStarCovered R (insert u S) := by
            refine ⟨insert v C, insert u (L.erase v), Function.update parent u v, ?_, ?_, ?_, ?_⟩
            · rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
              refine ⟨?_, ?_, ?_⟩
              · simp [hvu_ne]
              · exact fun h => huC h
              · exact Finset.disjoint_of_subset_right (Finset.erase_subset v L) hdisj
            · ext x
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase, ← hunion]
              by_cases hxv : x = v
              · subst hxv; simp [hvL]
              · tauto
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hxC
              · exact ⟨u, Finset.mem_insert_self _ _, by simp⟩
              · by_cases hxc : x = c
                · subst hxc
                  have hwu : w ≠ u := fun h => huL (h ▸ hwL)
                  exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hwv, hwL⟩),
                    by rw [Function.update_of_ne hwu, hpw]⟩
                · rcases hC x hxC with ⟨l, hlL, hpl⟩
                  have hlv : l ≠ v := fun h => hxc (hpl ▸ h ▸ rfl)
                  have hlu : l ≠ u := fun h => huL (h ▸ hlL)
                  exact ⟨l, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hlv, hlL⟩),
                    by rw [Function.update_of_ne hlu, hpl]⟩
            · intro l hl
              rcases Finset.mem_insert.mp hl with rfl | hlE
              · simp only [Function.update_self]
                exact ⟨Finset.mem_insert_self _ _, huv⟩
              · have hlL : l ∈ L := (Finset.mem_erase.mp hlE).2
                have hlu : l ≠ u := fun h => huL (h ▸ hlL)
                rw [Function.update_of_ne hlu]
                exact ⟨Finset.mem_insert_of_mem (hL l hlL).1, (hL l hlL).2⟩
          have hle := hcard_lt _ hS'
          rw [Finset.card_insert_of_notMem huS] at hle
          omega
        · push Not at hother
          have hvC : v ∉ C := Finset.disjoint_right.mp hdisj hvL
          have huC : u ∉ C := fun h => huS (hunion ▸ Finset.mem_union_left L h)
          have huL : u ∉ L := fun h => huS (hunion ▸ Finset.mem_union_right C h)
          have hcu : c ≠ u := fun h => huC (h ▸ hvc.1)
          have hcv : c ≠ v := fun h => hvC (h ▸ hvc.1)
          let p' := Function.update (Function.update parent u v) c v
          have hS' : isStarCovered R (insert u S) := by
            refine ⟨insert v (C.erase c), insert u (insert c (L.erase v)), p', ?_, ?_, ?_, ?_⟩
            · rw [Finset.disjoint_insert_left]
              refine ⟨?_, ?_⟩
              · simp [hvu_ne, hcv.symm]
              · rw [Finset.disjoint_insert_right, Finset.disjoint_insert_right]
                refine ⟨fun h => huC (Finset.mem_of_mem_erase h), ?_, ?_⟩
                · exact Finset.notMem_erase c C
                · exact Finset.disjoint_of_subset_left (Finset.erase_subset c C)
                    (Finset.disjoint_of_subset_right (Finset.erase_subset v L) hdisj)
            · ext x
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase, ← hunion]
              by_cases hxv : x = v
              · subst hxv; simp [hvL]
              · by_cases hxc : x = c
                · subst hxc; simp [hvc.1]
                · tauto
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hxE
              · refine ⟨u, Finset.mem_insert_self _ _, ?_⟩
                simp only [p', Function.update_of_ne hcu.symm, Function.update_self]
              · have hxc : x ≠ c := (Finset.mem_erase.mp hxE).1
                have hxC : x ∈ C := (Finset.mem_erase.mp hxE).2
                rcases hC x hxC with ⟨l, hlL, hpl⟩
                have hlv : l ≠ v := fun h => hxc (hpl ▸ h ▸ rfl)
                have hlu : l ≠ u := fun h => huL (h ▸ hlL)
                have hlc : l ≠ c := fun h => Finset.disjoint_left.mp hdisj hvc.1 (h ▸ hlL)
                refine ⟨l, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hlv, hlL⟩)), ?_⟩
                simp only [p', Function.update_of_ne hlc, Function.update_of_ne hlu, hpl]
            · intro l hl
              rcases Finset.mem_insert.mp hl with rfl | hl1
              · simp only [p', Function.update_of_ne hcu.symm, Function.update_self]
                exact ⟨Finset.mem_insert_self _ _, huv⟩
              · rcases Finset.mem_insert.mp hl1 with rfl | hl2
                · simp only [p', Function.update_self]
                  exact ⟨Finset.mem_insert_self _ _, hsym v c hvc.2⟩
                · have hlv : l ≠ v := (Finset.mem_erase.mp hl2).1
                  have hlL : l ∈ L := (Finset.mem_erase.mp hl2).2
                  have hlu : l ≠ u := fun h => huL (h ▸ hlL)
                  have hlc : l ≠ c := fun h => Finset.disjoint_left.mp hdisj hvc.1 (h ▸ hlL)
                  have hplc : parent l ≠ c := hother l hlL hlv
                  simp only [p', Function.update_of_ne hlc, Function.update_of_ne hlu]
                  exact ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hplc, (hL l hlL).1⟩), (hL l hlL).2⟩
          have hle := hcard_lt _ hS'
          rw [Finset.card_insert_of_notMem huS] at hle
          omega
    · have huC : u ∉ C := fun h => huS (hunion ▸ Finset.mem_union_left L h)
      have hvC : v ∉ C := fun h => hvS (hunion ▸ Finset.mem_union_left L h)
      have hvL : v ∉ L := fun h => hvS (hunion ▸ Finset.mem_union_right C h)
      have hS' : isStarCovered R (insert v (insert u S)) := by
        refine ⟨insert v C, insert u L, Function.update parent u v, ?_, ?_, ?_, ?_⟩
        · rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
          exact ⟨by simp [hvu_ne, hvL], huC, hdisj⟩
        · rw [Finset.insert_union, Finset.union_insert, hunion]
        · intro c hc
          rcases Finset.mem_insert.mp hc with rfl | hcC
          · exact ⟨u, Finset.mem_insert_self _ _, by simp⟩
          · rcases hC c hcC with ⟨l, hlL, hpl⟩
            have hlu : l ≠ u := fun h => huS (hunion ▸ Finset.mem_union_right C (h ▸ hlL))
            exact ⟨l, Finset.mem_insert_of_mem hlL, by rw [Function.update_of_ne hlu, hpl]⟩
        · intro l hl
          rcases Finset.mem_insert.mp hl with rfl | hlL
          · simp only [Function.update_self]
            exact ⟨Finset.mem_insert_self _ _, huv⟩
          · have hlu : l ≠ u := fun h => huS (hunion ▸ Finset.mem_union_right C (h ▸ hlL))
            rw [Function.update_of_ne hlu]
            exact ⟨Finset.mem_insert_of_mem (hL l hlL).1, (hL l hlL).2⟩
      have hle := hcard_lt _ hS'
      have hv_not : v ∉ insert u S := by simp [hvu_ne, hvS]
      rw [Finset.card_insert_of_notMem hv_not, Finset.card_insert_of_notMem huS] at hle
      omega
  have hLcompl : L = Cᶜ := by
    ext x
    simp only [Finset.mem_compl]
    constructor
    · intro hxL hxC
      exact Finset.disjoint_left.mp hdisj hxC hxL
    · intro hxC
      have hxU : x ∈ C ∪ L := by rw [hunion, hSuniv]; exact Finset.mem_univ x
      rcases Finset.mem_union.mp hxU with h | h
      · exact absurd h hxC
      · exact h
  rw [hLcompl] at hC hL
  exact ⟨C, parent, hC, hL⟩

private lemma sum_antitone_le_prefix {m : ℕ} (f : Fin m → ℕ)
    (hanti : ∀ i j : Fin m, i ≤ j → f j ≤ f i) (I : Finset (Fin m)) :
    I.sum f ≤ (Finset.univ.filter (fun i : Fin m => i.val < I.card)).sum f := by
  classical
  set P : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => i.val < I.card)
  have hPcard : P.card = I.card := by
    have hle : I.card ≤ m := by
      have := Finset.card_le_univ I
      simpa using this
    have hbij : P.card = (Finset.range I.card).card := by
      refine Finset.card_bij (fun (i : Fin m) _ => i.val) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro a _ b _ h
        exact Fin.ext h
      · intro x hx
        have hxm : x < m := lt_of_lt_of_le (Finset.mem_range.mp hx) hle
        exact ⟨⟨x, hxm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hx⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hdiff : (I \ P).card = (P \ I).card := by
    have h1 := Finset.card_sdiff_add_card_inter I P
    have h2 := Finset.card_sdiff_add_card_inter P I
    rw [Finset.inter_comm] at h2
    omega
  have hcard_eq : Fintype.card {a // a ∈ I \ P} = Fintype.card {a // a ∈ P \ I} := by simpa only [Fintype.card_coe] using hdiff
  obtain ⟨e⟩ := Fintype.card_eq.mp hcard_eq
  have hle_diff : (I \ P).sum f ≤ (P \ I).sum f := by
    have h1 : (I \ P).sum f = ∑ x : {a // a ∈ I \ P}, f x.val := (Finset.sum_attach _ _).symm
    have h2 : (P \ I).sum f = ∑ y : {a // a ∈ P \ I}, f y.val := (Finset.sum_attach _ _).symm
    rw [h1, h2]
    rw [← Equiv.sum_comp e (fun y : {a // a ∈ P \ I} => f y.val)]
    refine Finset.sum_le_sum fun x _ => ?_
    have hxP : x.val ∉ P := (Finset.mem_sdiff.mp x.property).2
    have hyP : (e x).val ∈ P := (Finset.mem_sdiff.mp (e x).property).1
    have hxge : I.card ≤ x.val.val := by
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hxP
      omega
    have hylt : (e x).val.val < I.card := (Finset.mem_filter.mp hyP).2
    exact hanti (e x).val x.val (Fin.le_def.mpr (by omega))
  have hI : I.sum f = (I \ P).sum f + (I ∩ P).sum f := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter I P), Finset.sdiff_union_inter]
  have hP : P.sum f = (P \ I).sum f + (P ∩ I).sum f := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter P I), Finset.sdiff_union_inter]
  rw [Finset.inter_comm] at hP
  omega

theorem wishpool_solution : wishpool_target_prop := by
  classical
  unfold wishpool_target_prop
  intro m partSize hm hpos hanti
  dsimp only
  let Vertex : Type := Σ i : Fin m, Fin (partSize i)
  let isTransversal : Set Vertex → Prop := fun A =>
    ∀ i : Fin m, ∃ x : Fin (partSize i), (⟨i, x⟩ : Vertex) ∈ A
  let partitionSizes : Set ℕ :=
    {k | ∃ blockOf : Vertex → Fin k,
      Function.Surjective blockOf ∧
      ∀ a : Fin k,
        ¬ isTransversal {v | blockOf v = a} ∧
        ∃ b : Fin k, b ≠ a ∧
          isTransversal ({v | blockOf v = a} ∪ {v | blockOf v = b})}
  let boundOf : ℕ → ℕ := fun t =>
    t + Finset.sum ((Finset.univ : Finset (Fin m)).filter (fun i => i.val < t))
      (fun i => partSize i - t + 1)
  let boundValues : Set ℕ :=
    {r | ∃ t : ℕ, 1 ≤ t ∧ t ≤ m ∧ (∀ i : Fin m, t ≤ partSize i) ∧ r = boundOf t}
  have hbv_ne : boundValues.Nonempty :=
    ⟨boundOf 1, 1, le_refl 1, by omega, hpos, rfl⟩
  have hbv_fin : boundValues.Finite := by
    refine Set.Finite.subset (Set.Finite.image boundOf (Set.finite_Icc 1 m)) ?_
    rintro r ⟨t, ht1, htm, _, rfl⟩
    exact ⟨t, ⟨ht1, htm⟩, rfl⟩
  let maximum : ℕ := hbv_fin.toFinset.max' (hbv_fin.toFinset_nonempty.mpr hbv_ne)
  have hmax_greatest_bv : IsGreatest boundValues maximum :=
    ⟨hbv_fin.mem_toFinset.mp (Finset.max'_mem _ _),
     fun r hr => Finset.le_max' _ r (hbv_fin.mem_toFinset.mpr hr)⟩
  have hbv_sub_ps : boundValues ⊆ partitionSizes := by
    rintro r ⟨t, ht1, htm, htle, rfl⟩
    let Small := {i : Fin m // i.val < t}
    let BlockIdx := Fin t ⊕ (Σ i : Small, Fin (partSize i.val - t + 1))
    have hcard : Fintype.card BlockIdx = boundOf t := by
      simp only [BlockIdx, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, boundOf]
      congr 1
      refine Finset.sum_bij (fun (x : Small) _ => x.val) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro i hi; exact ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩
    let e : BlockIdx ≃ Fin (boundOf t) := Fintype.equivFinOfCardEq hcard
    let rawBlock : Vertex → BlockIdx := fun v =>
      if hi : v.1.val < t then
        if hx : v.2.val < t - 1 then
          if hxi : v.2.val < v.1.val then
            Sum.inl ⟨v.2.val, by omega⟩
          else
            Sum.inl ⟨v.2.val + 1, by omega⟩
        else
          Sum.inr ⟨⟨v.1, hi⟩, ⟨v.2.val - (t - 1), by have := v.2.isLt; have := htle v.1; dsimp; omega⟩⟩
      else
        if hx : v.2.val < t then
          Sum.inl ⟨v.2.val, hx⟩
        else
          Sum.inl ⟨0, by omega⟩
    have hhit_inl : ∀ (j : Fin t) (i : Fin m), i.val ≠ j.val →
        ∃ x : Fin (partSize i), rawBlock ⟨i, x⟩ = Sum.inl j := by
      intro j i hij
      have hpi := htle i
      by_cases hit : i.val < t
      · by_cases hji : j.val < i.val
        · refine ⟨⟨j.val, by omega⟩, ?_⟩
          simp only [rawBlock, dif_pos hit, dif_pos (show j.val < t - 1 by omega), dif_pos hji]
        · refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
          simp only [rawBlock, dif_pos hit, dif_pos (show j.val - 1 < t - 1 by omega),
            dif_neg (show ¬ (j.val - 1 < i.val) by omega)]
          congr 1; apply Fin.ext; dsimp; omega
      · refine ⟨⟨j.val, by omega⟩, ?_⟩
        simp only [rawBlock, dif_neg hit, dif_pos j.isLt]
    have hsurj_raw : Function.Surjective rawBlock := by
      rintro (j | ⟨⟨i, hi⟩, y⟩)
      · have hi_ex : ∃ i : Fin m, i.val ≠ j.val :=
          if hj0 : j.val = 0 then ⟨⟨1, by omega⟩, by dsimp; omega⟩
          else ⟨⟨0, by omega⟩, by dsimp; omega⟩
        rcases hi_ex with ⟨i, hij⟩
        rcases hhit_inl j i hij with ⟨x, hx⟩
        exact ⟨⟨i, x⟩, hx⟩
      · have hpi := htle i
        have hy : y.val < partSize i - t + 1 := y.isLt
        refine ⟨⟨i, ⟨y.val + (t - 1), by omega⟩⟩, ?_⟩
        simp only [rawBlock, dif_pos hi, dif_neg (show ¬ (y.val + (t - 1) < t - 1) by omega)]
        congr 1
        refine Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
    have hnot_trans_raw : ∀ a : BlockIdx, ¬ isTransversal {v | rawBlock v = a} := by
      rintro (j | ⟨⟨i, hi⟩, y⟩) htr
      · rcases htr ⟨j.val, by omega⟩ with ⟨x, hx⟩
        change rawBlock ⟨⟨j.val, by omega⟩, x⟩ = Sum.inl j at hx
        dsimp only [rawBlock] at hx
        rw [dif_pos j.isLt] at hx
        by_cases hx1 : x.val < t - 1
        · rw [dif_pos hx1] at hx
          by_cases hx2 : x.val < j.val
          · rw [dif_pos hx2] at hx
            injection hx with hj; have := congrArg Fin.val hj; dsimp at this; omega
          · rw [dif_neg hx2] at hx
            injection hx with hj; have := congrArg Fin.val hj; dsimp at this; omega
        · rw [dif_neg hx1] at hx
          cases hx
      · let i' : Fin m := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        have hii' : i' ≠ i := by
          intro h
          have := congrArg Fin.val h
          by_cases h0 : i.val = 0
          · simp only [i', h0, ↓reduceIte] at this; omega
          · simp only [i', h0, ↓reduceIte] at this; omega
        rcases htr i' with ⟨x, hx⟩
        change rawBlock ⟨i', x⟩ = Sum.inr ⟨⟨i, hi⟩, y⟩ at hx
        dsimp only [rawBlock] at hx
        by_cases h1 : i'.val < t
        · rw [dif_pos h1] at hx
          by_cases h2 : x.val < t - 1
          · rw [dif_pos h2] at hx
            by_cases h3 : x.val < i'.val
            · rw [dif_pos h3] at hx; cases hx
            · rw [dif_neg h3] at hx; cases hx
          · rw [dif_neg h2] at hx
            injection hx with hsig
            have hi_eq : (⟨i', h1⟩ : Small) = ⟨i, hi⟩ := congrArg Sigma.fst hsig
            exact hii' (congrArg Subtype.val hi_eq)
        · rw [dif_neg h1] at hx
          by_cases h2 : x.val < t
          · rw [dif_pos h2] at hx; cases hx
          · rw [dif_neg h2] at hx; cases hx
    have hpartner_raw : ∀ a : BlockIdx, ∃ b : BlockIdx, b ≠ a ∧
        isTransversal ({v | rawBlock v = a} ∪ {v | rawBlock v = b}) := by
      rintro (j | ⟨⟨i, hi⟩, y⟩)
      · let j' : Fin m := ⟨j.val, by omega⟩
        let b : BlockIdx := Sum.inr ⟨⟨j', j.isLt⟩, ⟨0, by have := htle j'; omega⟩⟩
        refine ⟨b, by simp [b], fun i' => ?_⟩
        by_cases hij : i'.val = j.val
        · have hi_eq : i' = j' := Fin.ext hij
          rw [hi_eq]
          have hpi := htle j'
          refine ⟨⟨t - 1, by omega⟩, Or.inr ?_⟩
          change rawBlock ⟨j', ⟨t - 1, _⟩⟩ = b
          simp only [rawBlock, dif_pos (show j'.val < t from j.isLt), dif_neg (show ¬ (t - 1 < t - 1) by omega), b]
          simp
        · rcases hhit_inl j i' hij with ⟨x, hx⟩
          exact ⟨x, Or.inl hx⟩
      · let j : Fin t := ⟨i.val, hi⟩
        refine ⟨Sum.inl j, by simp, fun i' => ?_⟩
        by_cases hii' : i'.val = i.val
        · have hi_eq : i' = i := Fin.ext hii'
          rw [hi_eq]
          have hpi := htle i
          have hy : y.val < partSize i - t + 1 := y.isLt
          refine ⟨⟨y.val + (t - 1), by omega⟩, Or.inl ?_⟩
          change rawBlock ⟨i, ⟨y.val + (t - 1), _⟩⟩ = Sum.inr ⟨⟨i, hi⟩, y⟩
          simp only [rawBlock, dif_pos hi, dif_neg (show ¬ (y.val + (t - 1) < t - 1) by omega)]
          congr 1
          refine Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
        · rcases hhit_inl j i' hii' with ⟨x, hx⟩
          exact ⟨x, Or.inr hx⟩
    refine ⟨e ∘ rawBlock, e.surjective.comp hsurj_raw, fun a => ?_⟩
    have hset : ∀ x : BlockIdx, {v : Vertex | (e ∘ rawBlock) v = e x} = {v : Vertex | rawBlock v = x} := by
      intro x; ext v; simp [Function.comp]
    rw [← e.apply_symm_apply a, hset]
    refine ⟨hnot_trans_raw (e.symm a), ?_⟩
    rcases hpartner_raw (e.symm a) with ⟨b, hba, htr⟩
    refine ⟨e b, fun h => hba (e.injective h), ?_⟩
    rw [hset]
    exact htr
  have hps_le : ∀ k ∈ partitionSizes, k ≤ maximum := by
    rintro k ⟨blockOf, _, hcoal⟩
    have hk_pos : 0 < k := by
      have hv0 : Vertex := ⟨⟨0, by omega⟩, ⟨0, hpos ⟨0, by omega⟩⟩⟩
      exact Nat.pos_of_ne_zero (fun hk0 => by have := (blockOf hv0).isLt; omega)
    let R : Fin k → Fin k → Prop := fun a b =>
      a ≠ b ∧ isTransversal ({v | blockOf v = a} ∪ {v | blockOf v = b})
    have hRsym : ∀ a b, R a b → R b a := fun a b ⟨hab, htr⟩ =>
      ⟨hab.symm, by rw [Set.union_comm]; exact htr⟩
    have hRirr : ∀ a, ¬ R a a := fun a ⟨h, _⟩ => h rfl
    have hRdeg : ∀ a, ∃ b, R a b := fun a => by
      rcases (hcoal a).2 with ⟨b, hba, htr⟩
      exact ⟨b, hba.symm, htr⟩
    obtain ⟨C, parent, hC, hL⟩ := star_forest_of_no_isolated R hRsym hRirr hRdeg
    set s : ℕ := C.card
    have hs_pos : 1 ≤ s := by
      by_contra hs0
      have hCe : C = ∅ := Finset.card_eq_zero.mp (by omega)
      have ha : (⟨0, hk_pos⟩ : Fin k) ∈ Cᶜ := by simp [hCe]
      have := (hL ⟨0, hk_pos⟩ ha).1
      simp [hCe] at this
    choose leaf hleaf_mem hleaf_par using hC
    have hs_le : ∀ i : Fin m, s ≤ partSize i := by
      intro i
      have hpair_hit : ∀ c (hc : c ∈ C), ∃ x : Fin (partSize i),
          blockOf ⟨i, x⟩ = c ∨ blockOf ⟨i, x⟩ = leaf c hc := by
        intro c hc
        have hlc := (hL (leaf c hc) (hleaf_mem c hc)).2.2
        rw [hleaf_par c hc] at hlc
        rcases hlc i with ⟨x, hx | hx⟩
        · exact ⟨x, Or.inr hx⟩
        · exact ⟨x, Or.inl hx⟩
      choose witness hwit using hpair_hit
      have hinj : Function.Injective (fun c : {c // c ∈ C} => witness c.val c.property) := by
        intro c1 c2 heq
        dsimp only at heq
        have h1 := hwit c1.val c1.property
        have h2 := hwit c2.val c2.property
        rw [heq] at h1
        have hC_ne_L : ∀ x ∈ C, ∀ y ∈ Cᶜ, x ≠ y := fun x hx y hy h => Finset.mem_compl.mp hy (h ▸ hx)
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact Subtype.ext (h1.symm.trans h2)
        · exact absurd (h1.symm.trans h2) (hC_ne_L c1.val c1.property _ (hleaf_mem c2.val c2.property))
        · exact absurd (h2.symm.trans h1) (hC_ne_L c2.val c2.property _ (hleaf_mem c1.val c1.property))
        · have hle : leaf c1.val c1.property = leaf c2.val c2.property := h1.symm.trans h2
          have hp1 := hleaf_par c1.val c1.property
          have hp2 := hleaf_par c2.val c2.property
          exact Subtype.ext (by rw [← hp1, hle, hp2])
      have hcard_le := Fintype.card_le_of_injective _ hinj
      simpa only [Fintype.card_coe, Fintype.card_fin] using hcard_le
    have hmiss : ∀ c : Fin k, ∃ i : Fin m, ∀ x : Fin (partSize i), blockOf ⟨i, x⟩ ≠ c := by
      intro c
      have hnt := (hcoal c).1
      unfold isTransversal at hnt
      push Not at hnt
      exact hnt
    choose f hf using hmiss
    let I : Finset (Fin m) := C.image f
    set q : ℕ := I.card
    have hq_pos : 1 ≤ q := by
      have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
      exact Finset.card_pos.mpr (hCne.image f)
    have hq_le_m : q ≤ m := by
      have := Finset.card_le_univ I; simpa using this
    have hq_le_s : q ≤ s := Finset.card_image_le
    have hpart_ineq : ∀ i ∈ I,
        (Cᶜ.filter (fun l => f (parent l) = i)).card + (C.filter (fun c => f c ≠ i)).card ≤
          partSize i := by
      intro i _
      let Li := Cᶜ.filter (fun l => f (parent l) = i)
      let Ci := C.filter (fun c => f c ≠ i)
      have hLi_hit : ∀ l ∈ Li, ∃ x : Fin (partSize i), blockOf ⟨i, x⟩ = l := by
        intro l hl
        have hlC : l ∈ Cᶜ := (Finset.mem_filter.mp hl).1
        have hfp : f (parent l) = i := (Finset.mem_filter.mp hl).2
        rcases (hL l hlC).2.2 i with ⟨x, hx | hx⟩
        · exact ⟨x, hx⟩
        · exfalso
          have hbad := hf (parent l)
          rw [hfp] at hbad
          exact hbad x hx
      have hCi_hit : ∀ c (hc : c ∈ Ci), ∃ x : Fin (partSize i),
          blockOf ⟨i, x⟩ = c ∨ blockOf ⟨i, x⟩ = leaf c (Finset.mem_filter.mp hc).1 := by
        intro c hc
        have hcC : c ∈ C := (Finset.mem_filter.mp hc).1
        have hlc := (hL (leaf c hcC) (hleaf_mem c hcC)).2.2
        rw [hleaf_par c hcC] at hlc
        rcases hlc i with ⟨x, hx | hx⟩
        · exact ⟨x, Or.inr hx⟩
        · exact ⟨x, Or.inl hx⟩
      choose wL hwL using hLi_hit
      choose wC hwC using hCi_hit
      let g : {l // l ∈ Li} ⊕ {c // c ∈ Ci} → Fin (partSize i) :=
        Sum.elim (fun l => wL l.val l.property) (fun c => wC c.val c.property)
      have hginj : Function.Injective g := by
        have hC_ne_L : ∀ x ∈ C, ∀ y ∈ Cᶜ, x ≠ y := fun x hx y hy h => Finset.mem_compl.mp hy (h ▸ hx)
        rintro (l1 | c1) (l2 | c2) heq
        · simp only [g, Sum.elim_inl] at heq
          have h1 := hwL l1.val l1.property
          have h2 := hwL l2.val l2.property
          rw [heq] at h1
          exact congrArg Sum.inl (Subtype.ext (h1.symm.trans h2))
        · simp only [g, Sum.elim_inl, Sum.elim_inr] at heq
          have h1 := hwL l1.val l1.property
          have h2 := hwC c2.val c2.property
          rw [heq] at h1
          have hl1C : l1.val ∈ Cᶜ := (Finset.mem_filter.mp l1.property).1
          have hc2C : c2.val ∈ C := (Finset.mem_filter.mp c2.property).1
          rcases h2 with h2 | h2
          · exact absurd (h2.symm.trans h1) (hC_ne_L c2.val hc2C l1.val hl1C)
          · have hll : l1.val = leaf c2.val hc2C := h1.symm.trans h2
            have hp : parent l1.val = c2.val := by rw [hll, hleaf_par c2.val hc2C]
            have hf1 : f (parent l1.val) = i := (Finset.mem_filter.mp l1.property).2
            have hf2 : f c2.val ≠ i := (Finset.mem_filter.mp c2.property).2
            exact absurd (hp ▸ hf1) hf2
        · simp only [g, Sum.elim_inr, Sum.elim_inl] at heq
          have h1 := hwC c1.val c1.property
          have h2 := hwL l2.val l2.property
          rw [heq] at h1
          have hl2C : l2.val ∈ Cᶜ := (Finset.mem_filter.mp l2.property).1
          have hc1C : c1.val ∈ C := (Finset.mem_filter.mp c1.property).1
          rcases h1 with h1 | h1
          · exact absurd (h1.symm.trans h2) (hC_ne_L c1.val hc1C l2.val hl2C)
          · have hll : l2.val = leaf c1.val hc1C := h2.symm.trans h1
            have hp : parent l2.val = c1.val := by rw [hll, hleaf_par c1.val hc1C]
            have hf2 : f (parent l2.val) = i := (Finset.mem_filter.mp l2.property).2
            have hf1 : f c1.val ≠ i := (Finset.mem_filter.mp c1.property).2
            exact absurd (hp ▸ hf2) hf1
        · simp only [g, Sum.elim_inr] at heq
          have h1 := hwC c1.val c1.property
          have h2 := hwC c2.val c2.property
          rw [heq] at h1
          have hc1C : c1.val ∈ C := (Finset.mem_filter.mp c1.property).1
          have hc2C : c2.val ∈ C := (Finset.mem_filter.mp c2.property).1
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact congrArg Sum.inr (Subtype.ext (h1.symm.trans h2))
          · exact absurd (h1.symm.trans h2) (hC_ne_L c1.val hc1C _ (hleaf_mem c2.val hc2C))
          · exact absurd (h2.symm.trans h1) (hC_ne_L c2.val hc2C _ (hleaf_mem c1.val hc1C))
          · have hll : leaf c1.val hc1C = leaf c2.val hc2C := h1.symm.trans h2
            exact congrArg Sum.inr (Subtype.ext (by rw [← hleaf_par c1.val hc1C, hll, hleaf_par c2.val hc2C]))
      have hcard_le := Fintype.card_le_of_injective g hginj
      simpa only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] using hcard_le
    have hsum_L : I.sum (fun i => (Cᶜ.filter (fun l => f (parent l) = i)).card) = Cᶜ.card := by
      have hdisj_L : (I : Set (Fin m)).PairwiseDisjoint (fun i => Cᶜ.filter (fun l => f (parent l) = i)) := by
        intro i _ j _ hij
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro l hli hlj
        exact hij ((Finset.mem_filter.mp hli).2.symm.trans (Finset.mem_filter.mp hlj).2)
      rw [← Finset.card_biUnion hdisj_L]
      congr 1
      ext l
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hl, _⟩; exact hl
      · intro hl
        exact ⟨f (parent l), Finset.mem_image_of_mem f (hL l hl).1, hl, rfl⟩
    have hsum_Ceq : I.sum (fun i => (C.filter (fun c => f c = i)).card) = s := by
      have hdisj_C : (I : Set (Fin m)).PairwiseDisjoint (fun i => C.filter (fun c => f c = i)) := by
        intro i _ j _ hij
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro c hci hcj
        exact hij ((Finset.mem_filter.mp hci).2.symm.trans (Finset.mem_filter.mp hcj).2)
      rw [← Finset.card_biUnion hdisj_C]
      congr 1
      ext c
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hc, _⟩; exact hc
      · intro hc; exact ⟨f c, Finset.mem_image_of_mem f hc, hc, rfl⟩
    have hsum_Cne : I.sum (fun i => (C.filter (fun c => f c ≠ i)).card) + s = q * s := by
      have hsplit : ∀ i ∈ I, (C.filter (fun c => f c ≠ i)).card + (C.filter (fun c => f c = i)).card = s := by
        intro i _
        rw [add_comm]
        exact Finset.card_filter_add_card_filter_not (fun c => f c = i)
      calc
        I.sum (fun i => (C.filter (fun c => f c ≠ i)).card) + s
            = I.sum (fun i => (C.filter (fun c => f c ≠ i)).card) +
              I.sum (fun i => (C.filter (fun c => f c = i)).card) := by rw [hsum_Ceq]
        _ = I.sum (fun i => (C.filter (fun c => f c ≠ i)).card + (C.filter (fun c => f c = i)).card) :=
            (Finset.sum_add_distrib).symm
        _ = I.sum (fun _ => s) := Finset.sum_congr rfl hsplit
        _ = q * s := by simp [q]
    have hsum_ineq : Cᶜ.card + q * s ≤ I.sum partSize + s := by
      have h1 := Finset.sum_le_sum hpart_ineq
      rw [Finset.sum_add_distrib, hsum_L] at h1
      change Cᶜ.card + I.sum (fun i => (C.filter (fun c => f c ≠ i)).card) ≤ I.sum partSize at h1
      omega
    have hk_eq : s + Cᶜ.card = k := by
      have h1 := Finset.card_add_card_compl C
      rw [Fintype.card_fin] at h1
      exact h1
    by_cases hq2 : 2 ≤ q
    · have hbv_q : boundOf q ∈ boundValues :=
        ⟨q, hq_pos, hq_le_m, fun i => le_trans hq_le_s (hs_le i), rfl⟩
      have hle_max : boundOf q ≤ maximum := hmax_greatest_bv.2 hbv_q
      have hpref := sum_antitone_le_prefix partSize hanti I
      have hPcard : (Finset.univ.filter (fun i : Fin m => i.val < q)).card = q := by
        have hbij : (Finset.univ.filter (fun i : Fin m => i.val < q)).card = (Finset.range q).card := by
          refine Finset.card_bij (fun (i : Fin m) _ => i.val) ?_ ?_ ?_
          · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
          · intro a _ b _ h; exact Fin.ext h
          · intro x hx
            exact ⟨⟨x, lt_of_lt_of_le (Finset.mem_range.mp hx) hq_le_m⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hx⟩, rfl⟩
        rw [hbij, Finset.card_range]
      have hbound_q : boundOf q + q * q =
          (Finset.univ.filter (fun i : Fin m => i.val < q)).sum partSize + 2 * q := by
        dsimp only [boundOf]
        have hsum_add : (Finset.univ.filter (fun i : Fin m => i.val < q)).sum (fun i => partSize i - q + 1) +
            (Finset.univ.filter (fun i : Fin m => i.val < q)).sum (fun _ => q) =
            (Finset.univ.filter (fun i : Fin m => i.val < q)).sum (fun i => partSize i + 1) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hqi : q ≤ partSize i := le_trans hq_le_s (hs_le i)
          omega
        have hsum_one : (Finset.univ.filter (fun i : Fin m => i.val < q)).sum (fun i => partSize i + 1) =
            (Finset.univ.filter (fun i : Fin m => i.val < q)).sum partSize + q := by
          rw [Finset.sum_add_distrib, Finset.sum_const, hPcard]; simp
        have hsum_q : (Finset.univ.filter (fun i : Fin m => i.val < q)).sum (fun _ => q) = q * q := by
          rw [Finset.sum_const, hPcard]; simp
        omega
      have hk_le_bq : k ≤ boundOf q := by
        zify at hsum_ineq hk_eq hpref hbound_q hq2 hq_le_s ⊢
        nlinarith
      exact le_trans hk_le_bq hle_max
    · have hq1 : q = 1 := by omega
      obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hq1
      have hk_le : k ≤ partSize i0 + s := by
        rw [hi0, Finset.sum_singleton] at hsum_ineq
        rw [hq1, one_mul] at hsum_ineq
        omega
      have hp0_ge : partSize i0 ≤ partSize ⟨0, by omega⟩ :=
        hanti ⟨0, by omega⟩ i0 (Fin.le_def.mpr (Nat.zero_le _))
      by_cases hs1 : s = 1
      · have hbv_1 : boundOf 1 ∈ boundValues := ⟨1, le_refl 1, by omega, hpos, rfl⟩
        have hle_max : boundOf 1 ≤ maximum := hmax_greatest_bv.2 hbv_1
        have hfilt1 : Finset.univ.filter (fun i : Fin m => i.val < 1) = {⟨0, by omega⟩} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro h; exact Fin.ext (by dsimp; omega)
          · rintro rfl; simp
        have hb1 : boundOf 1 = partSize ⟨0, by omega⟩ + 1 := by
          dsimp only [boundOf]
          rw [hfilt1, Finset.sum_singleton]
          have := hpos ⟨0, by omega⟩
          omega
        omega
      · set t : ℕ := min s m
        have ht2 : 2 ≤ t := by omega
        have htm : t ≤ m := min_le_right s m
        have hts : t ≤ s := min_le_left s m
        have htle : ∀ i : Fin m, t ≤ partSize i := fun i => le_trans hts (hs_le i)
        have hbv_t : boundOf t ∈ boundValues := ⟨t, by omega, htm, htle, rfl⟩
        have hle_max : boundOf t ≤ maximum := hmax_greatest_bv.2 hbv_t
        let Pt : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => i.val < t)
        have hPt_card : Pt.card = t := by
          have hbij : Pt.card = (Finset.range t).card := by
            refine Finset.card_bij (fun (i : Fin m) _ => i.val) ?_ ?_ ?_
            · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
            · intro a _ b _ h; exact Fin.ext h
            · intro x hx
              exact ⟨⟨x, lt_of_lt_of_le (Finset.mem_range.mp hx) htm⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hx⟩, rfl⟩
          rw [hbij, Finset.card_range]
        have h0_mem : (⟨0, by omega⟩ : Fin m) ∈ Pt := by
          simp only [Pt, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have hsum_Pt : partSize ⟨0, by omega⟩ + (t - 1) * s ≤ Pt.sum partSize := by
          have hadd : partSize ⟨0, by omega⟩ + (Pt.erase ⟨0, by omega⟩).sum partSize = Pt.sum partSize :=
            Finset.add_sum_erase Pt partSize h0_mem
          have hrest : (t - 1) * s ≤ (Pt.erase ⟨0, by omega⟩).sum partSize := by
            calc
              (t - 1) * s = (Pt.erase ⟨0, by omega⟩).sum (fun _ => s) := by
                rw [Finset.sum_const, Finset.card_erase_of_mem h0_mem, hPt_card]; simp
              _ ≤ (Pt.erase ⟨0, by omega⟩).sum partSize := Finset.sum_le_sum fun i _ => hs_le i
          omega
        have hbound_t : boundOf t + t * t = Pt.sum partSize + 2 * t := by
          dsimp only [boundOf]
          have hsum_add : Pt.sum (fun i => partSize i - t + 1) + Pt.sum (fun _ => t) =
              Pt.sum (fun i => partSize i + 1) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            have := htle i; omega
          have hsum_one : Pt.sum (fun i => partSize i + 1) = Pt.sum partSize + t := by
            rw [Finset.sum_add_distrib, Finset.sum_const, hPt_card]; simp
          have hsum_t : Pt.sum (fun _ => t) = t * t := by
            rw [Finset.sum_const, hPt_card]; simp
          change t + Pt.sum (fun i => partSize i - t + 1) + t * t = Pt.sum partSize + 2 * t
          omega
        have hle_bt : partSize i0 + s ≤ boundOf t := by
          zify [show 1 ≤ t by omega] at hsum_Pt hbound_t hp0_ge ht2 hts ⊢
          nlinarith
        exact le_trans (le_trans hk_le hle_bt) hle_max
  exact ⟨maximum, ⟨hbv_sub_ps hmax_greatest_bv.1, hps_le⟩, hmax_greatest_bv⟩
