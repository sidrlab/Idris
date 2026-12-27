(* W11. The definitions and the statements of the results, then the assumptions of the
   results; those of the lemmas are in AuditW11Lemmas. The readers of CodecAlg and
   CodecTypesAlg are not printed: by dec_unique the laws leave no choice of a reader. *)
From Stdlib Require Import String List Arith.
From Idris Require CodecSpec CodecAlg CodecRefl CodecTextRefl CodecTypesAlg CodecTypesRefl
  TheoremsCodec TheoremsObj TheoremsOrder TheoremsArea TheoremsEnc TheoremsEncQ TheoremsEncT
  TheoremsExact ExamplesW11 ExamplesEnc ExamplesEncQ ExamplesEncT ExamplesTypes OmissionsW11.
Import ListNotations.
Local Open Scope nat_scope.
Set Printing Width 100.
Print CodecSpec.byte.
Print CodecSpec.be.
Print CodecSpec.be_value.
Print CodecSpec.LexLt.
Print CodecSpec.Format.
Print CodecSpec.on.
Print CodecSpec.fPair.
Print CodecSpec.u64.
Print CodecSpec.sid.
Print CodecSpec.fBytes.
Print CodecSpec.utf8_scalar.
Print CodecSpec.utf8.
Print CodecSpec.fText.
Print CodecSpec.fList.
Print CodecSpec.fSet.
Print CodecSpec.by_enc.
Print CodecSpec.Con.
Print CodecSpec.fNoArgs.
Print CodecSpec.con0.
Print CodecSpec.fSum.
Print CodecSpec.Fields.
Print CodecSpec.field.
Print CodecSpec.follow.
Print CodecSpec.fRow.
Print CodecSpec.fBool.
Print CodecSpec.fOption.
Print CodecSpec.fPat.
Print CodecSpec.fAnchorStatus.
Print CodecSpec.fEffect.
Print CodecSpec.fOp.
Print CodecSpec.fTSt.
Print CodecSpec.fKind.
Print CodecSpec.fReason.
Print CodecSpec.fEmpty.
Print CodecSpec.tag_SQ.
Print CodecSpec.tag_ST.
Print CodecSpec.KnownTags.
Print CodecSpec.EntryRest.
Print CodecSpec.AnchorRest.
Print CodecSpec.PolicyRest.
Print CodecSpec.RecordRest.
Print CodecSpec.Label.
Print CodecSpec.label_ds.
Print CodecSpec.reserved_labels.
Print CodecSpec.LabelTy.
Print CodecSpec.ascii_bytes.
Print CodecSpec.fObj.
Print CodecSpec.Ty.
Print CodecSpec.den.
Print CodecSpec.dig.
Print CodecSpec.did.
Print CodecSpec.entry_rest.
Print CodecSpec.fEntry.
Print CodecSpec.fBasis.
Print CodecSpec.anchor_rest.
Print CodecSpec.fAnchor.
Print CodecSpec.fManifest.
Print CodecSpec.fRule.
Print CodecSpec.fAuthEntry.
Print CodecSpec.policy_rest.
Print CodecSpec.fPolicy.
Print CodecSpec.fContext.
Print CodecSpec.fPay.
Print CodecSpec.fRawUnit.
Print CodecSpec.fPageRequest.
Print CodecSpec.fFrame.
Print CodecSpec.fSQBody.
Print CodecSpec.fSTBody.
Print CodecSpec.fSItem.
Print CodecSpec.fSk.
Print CodecSpec.fTP.
Print CodecSpec.record_rest.
Print CodecSpec.fRecord.
Print CodecSpec.fSeg.
Print CodecSpec.fPageSt.
Print CodecSpec.fQuoteOut.
Print CodecSpec.fTransOut.
Print CodecSpec.fDecision.
Print CodecSpec.fItem.
Print CodecSpec.fHeader.
Print CodecSpec.fUnit.
Print CodecSpec.label_fmt.
Print CodecSpec.obj.
Print CodecSpec.digest.
Print CodecSpec.fmt.
Print CodecSpec.NumberOk.
Print CodecSpec.FrameFits.
Print CodecSpec.HashOk.
Print CodecSpec.Fits.
Print CodecSpec.C1.
Print CodecSpec.C2.
Print CodecSpec.C3.
Print CodecSpec.C1r.
Print CodecSpec.C5.
Print CodecSpec.Lawful.
Print CodecSpec.C1_codec.
Print CodecSpec.C2_codec.
Print CodecSpec.C3_codec.
Print CodecSpec.C1r_codec.
Print CodecSpec.Lawful_over.
Print CodecSpec.C4_for.
Print CodecSpec.C4.
Print CodecSpec.C4_any.
Print CodecSpec.Obj_codec.
Print CodecSpec.Digest_codec.
Print CodecSpec.Ordered.
Print CodecSpec.ordered_ty.
Print CodecSpec.ordered_by.
Print CodecSpec.ordered_fmt.
Print CodecSpec.C5_codec.
Print CodecSpec.EncParams.
Print CodecSpec.R_ENC.
Print CodecSpec.R_ENC3.
Print CodecRefl.C2r.
Print CodecRefl.Laws.
Check @CodecRefl.dec_c1.
Check @CodecRefl.dec_c2.
Check @CodecRefl.laws_bytes.
Check @CodecRefl.laws_set.
Check @CodecTextRefl.pScalar_inv.
Check @CodecTypesRefl.laws_sitem.
Check @CodecTypesRefl.laws_label.
Check @CodecTypesRefl.laws_all.
Check @TheoremsCodec.C1r_holds.
Check @TheoremsCodec.C1_holds.
Check @TheoremsCodec.C2r_holds.
Check @TheoremsCodec.C2_holds.
Check @TheoremsCodec.dec_iff.
Check @TheoremsCodec.dec_unique.
Check @TheoremsCodec.codec_unique.
Check @TheoremsCodec.c3_sitem.
Check @TheoremsCodec.c3_sk.
Check @TheoremsCodec.C3_holds.
Check @TheoremsCodec.no_prefix.
Print TheoremsCodec.Seq.
Print TheoremsCodec.fSeq.
Check @TheoremsCodec.sequences_c3.
Check @TheoremsCodec.concat_injective.
Check @TheoremsCodec.ends_refused.
Print TheoremsCodec.OneList.
Check @TheoremsCodec.sets_one_list.
Check @TheoremsCodec.manifest_refused.
Check @TheoremsCodec.page_refused.
Print TheoremsCodec.Damaged.
Check @TheoremsCodec.damaged_item_refused.
Check @TheoremsCodec.damaged_skeleton_refused.
Print TheoremsCodec.search.
Check @TheoremsCodec.Lawful_over_holds.
Check @TheoremsCodec.primitives_lawful.
Check @TheoremsCodec.registry_sums.
Print TheoremsObj.all_labels.
Print TheoremsObj.label_strings.
Check @TheoremsObj.labels_distinct.
Check @TheoremsObj.label_ds_inj.
Check @TheoremsObj.label_short.
Check @TheoremsObj.C4_any_holds.
Check @TheoremsObj.C4_holds.
Check @TheoremsObj.Obj_holds.
Check @TheoremsObj.other_objects.
Check @TheoremsObj.Digest_holds.
Check @TheoremsObj.address_first.
Check @TheoremsOrder.be_order.
Print TheoremsOrder.width.
Print TheoremsOrder.number.
Check @TheoremsOrder.C5_holds.
Check @TheoremsOrder.zero_width.
Check @TheoremsOrder.C5_sets.
Check @TheoremsOrder.anchors_by_enc.
Check @TheoremsArea.area_text.
Check @TheoremsArea.area_policy.
Check @TheoremsArea.area_context.
Print TheoremsArea.texts_valid.
Check @TheoremsArea.area_manifest.
Print TheoremsArea.tag_kept.
Check @TheoremsArea.area_sk.
Print TheoremsEnc.Inputs.
Print TheoremsEnc.Premises.
Check @TheoremsEnc.premises_enc.
Check @TheoremsEnc.header_widths.
Check @TheoremsEnc.header_time.
Check @TheoremsEnc.header_enc.
Print TheoremsEnc.FrameOk.
Check @TheoremsEnc.list_widths.
Check @TheoremsEnc.list_enc.
Check @TheoremsEnc.unit_reduced.
Check @TheoremsEnc.kid_needed.
Check @TheoremsEnc.enc_by_facts.
Check @TheoremsEnc.enc_without_facts.
Print TheoremsEnc.sk_of.
Print TheoremsEnc.params_of.
Print TheoremsEnc.env_of.
Check @TheoremsEnc.widths_exact.
Check @TheoremsEncQ.admitQ_aoff.
Check @TheoremsEncQ.quote_text.
Check @TheoremsEncQ.quote_span.
Check @TheoremsEncQ.quote_time.
Check @TheoremsEncQ.quote_page.
Check @TheoremsEncQ.quote_enc.
Check @TheoremsEncQ.unit_reduced_trans.
Check @TheoremsEncQ.enc_by_trans.
Check @TheoremsEncQ.enc_without_trans.
Print TheoremsEncT.HasTrans.
Print TheoremsEncT.Carried.
Check @TheoremsEncT.trans_segs.
Check @TheoremsEncT.trans_time.
Check @TheoremsEncT.trans_enc.
Check @TheoremsEncT.unit_enc.
Check @TheoremsEncT.ENC3_holds.
Check @TheoremsEncT.ENC_holds.
Print TheoremsEncT.codec_gate.
Check @TheoremsEncT.codec_encparams.
Check @TheoremsEncT.codec_enc.
Check @TheoremsEncT.output_read.
Print TheoremsExact.Occurs.
Print TheoremsExact.w_entry.
Print TheoremsExact.w_man.
Print TheoremsExact.w_rule.
Print TheoremsExact.w_policy.
Print TheoremsExact.w_ctx.
Print TheoremsExact.w_item.
Print TheoremsExact.w_params.
Print TheoremsExact.w_env.
Print TheoremsExact.w_quote.
Check @TheoremsExact.witness.
Check @TheoremsExact.quote_exact.
Print TheoremsExact.page_anchor.
Print TheoremsExact.page_anchors.
Check @TheoremsExact.pages_exact.
Check @TheoremsExact.quote_extremes.
Check @TheoremsExact.pages_extreme.
Print ExamplesW11.s1.
Print ExamplesW11.bs.
Print ExamplesW11.n8.
Print ExamplesW11.read.
Check @ExamplesW11.ends.
Print ExamplesW11.page_of.
Check @ExamplesW11.page_sets.
Print ExamplesW11.entry.
Print ExamplesW11.anchor.
Print ExamplesW11.again.
Check @ExamplesW11.manifest_sets.
Print ExamplesW11.frame.
Print ExamplesW11.sq_body.
Check @ExamplesW11.known_tags.
Check @ExamplesW11.other_tags.
Check @ExamplesW11.skeletons.
Check @ExamplesW11.borders.
Print ExamplesW11.read_O.
Check @ExamplesW11.objects.
Print ExamplesW11.len_hash.
Check @ExamplesW11.digests.
Check @ExamplesW11.swapped_entries.
Check @ExamplesW11.repeated_anchor.
Check @ExamplesW11.damaged_items.
Print ExamplesW11.s2.
Check @ExamplesW11.order_255_256.
Check @ExamplesW11.order_last_bytes.
Print ExamplesW11.pair2.
Check @ExamplesW11.order_pairs.
Check @ExamplesW11.order_used.
Check @ExamplesW11.order_width.
Check @ExamplesW11.order_anchors.
Print ExamplesEnc.codec_p.
Print ExamplesEnc.resp.
Print ExamplesEnc.env_w.
Print ExamplesEnc.unit_w.
Print ExamplesEnc.unit_bad.
Print ExamplesEnc.sk_empty.
Print ExamplesEnc.sk_refused.
Print ExamplesEnc.header_w.
Print ExamplesEnc.list_w.
Check @ExamplesEnc.runs_out.
Check @ExamplesEnc.runs_enc.
Check @ExamplesEnc.runs_bytes.
Check @ExamplesEnc.kid_width.
Check @ExamplesEnc.kid_width_empty.
Print ExamplesEncQ.e5.
Print ExamplesEncQ.M_q.
Print ExamplesEncQ.env_q.
Print ExamplesEncQ.unit_q.
Print ExamplesEncQ.ask_page.
Print ExamplesEncQ.l_pages.
Print ExamplesEncQ.l_texts.
Print ExamplesEncQ.quote.
Print ExamplesEncQ.both_pages.
Print ExamplesEncQ.out_pages.
Print ExamplesEncQ.out_texts.
Check @ExamplesEncQ.quotes_out.
Check @ExamplesEncQ.quotes_enc.
Check @ExamplesEncQ.quotes_read.
Check @ExamplesEncQ.quote_bytes.
Check @ExamplesEncQ.pages_256.
Check @ExamplesEncQ.pages_0.
Print ExamplesEncT.p_c.
Check @ExamplesEncT.p_c_params.
Check @ExamplesEncT.p_c_releases.
Print ExamplesEncT.sk_mixed.
Print ExamplesEncT.env_m2.
Print ExamplesEncT.gs2.
Print ExamplesEncT.e2.
Print ExamplesEncT.r2.
Print ExamplesEncT.env_2.
Print ExamplesEncT.sk_2.
Print ExamplesEncT.head_t.
Print ExamplesEncT.quote_t.
Print ExamplesEncT.trans_of.
Print ExamplesEncT.trans_t.
Print ExamplesEncT.item_t.
Print ExamplesEncT.out_i.
Print ExamplesEncT.out_mixed.
Print ExamplesEncT.out_2.
Print ExamplesEncT.runs_t.
Check @ExamplesEncT.runs_t_out.
Check @ExamplesEncT.runs_t_enc.
Check @ExamplesEncT.trans_bytes.
Print ExamplesEncT.p_t.
Check @ExamplesEncT.target_width.
Check @ExamplesEncT.target_needed.
Print ExamplesEncT.r_any.
Print ExamplesEncT.env_any.
Check @ExamplesEncT.record_width.
Check @ExamplesEncT.prov_needed.
Print ExamplesTypes.v_entry.
Print ExamplesTypes.v_entry0.
Print ExamplesTypes.v_basis.
Print ExamplesTypes.v_anchor.
Print ExamplesTypes.v_anchor2.
Print ExamplesTypes.v_manifest.
Print ExamplesTypes.v_rule.
Print ExamplesTypes.v_rule2.
Print ExamplesTypes.v_auth.
Print ExamplesTypes.v_auth2.
Print ExamplesTypes.v_policy.
Print ExamplesTypes.v_policy0.
Print ExamplesTypes.v_context.
Print ExamplesTypes.v_sk.
Print ExamplesTypes.v_tp.
Print ExamplesTypes.v_pay.
Print ExamplesTypes.v_record.
Print ExamplesTypes.v_seg.
Print ExamplesTypes.v_page.
Print ExamplesTypes.v_quote.
Print ExamplesTypes.v_trans.
Print ExamplesTypes.v_trans0.
Print ExamplesTypes.v_header.
Print ExamplesTypes.v_items.
Print ExamplesTypes.sample.
Check @ExamplesTypes.samples_enc.
Check @ExamplesTypes.samples_read.
Check @ExamplesTypes.enumerations_read.
Check @ExamplesTypes.numbers_refused.
Print ExamplesTypes.scalars_of.
Print ExamplesTypes.read_text.
Check @ExamplesTypes.text_lengths.
Print ExamplesTypes.edges.
Check @ExamplesTypes.edges_read.
Print ExamplesTypes.refused_texts.
Check @ExamplesTypes.texts_refused.
Check @ExamplesTypes.greatest_scalar.
Check @ExamplesTypes.above_scalars.
Print ExamplesTypes.s32.
Check @ExamplesTypes.sk1_listing.
Print OmissionsW11.over.
Check @OmissionsW11.same_bytes.
Check @OmissionsW11.outside.
Print OmissionsW11.any_tag.
Print OmissionsW11.sq_one.
Print OmissionsW11.sx_zero.
Check @OmissionsW11.known_tag_needed.
Print OmissionsW11.with_page.
Print OmissionsW11.sk_page.
Check @OmissionsW11.frame_needed.
Check @OmissionsW11.fits_needed.
Check @OmissionsW11.width_needed.
Print OmissionsW11.any_rev.
Check @OmissionsW11.width_needed_c4.
Check @OmissionsW11.width_needed_c5.
Check @OmissionsW11.valid_needed.
Check @OmissionsW11.order_needed.
Print Assumptions CodecTypesRefl.laws_sitem.
Print Assumptions CodecTypesRefl.laws_label.
Print Assumptions CodecTypesRefl.laws_all.
Print Assumptions TheoremsCodec.C1r_holds.
Print Assumptions TheoremsCodec.C1_holds.
Print Assumptions TheoremsCodec.C2r_holds.
Print Assumptions TheoremsCodec.C2_holds.
Print Assumptions TheoremsCodec.dec_iff.
Print Assumptions TheoremsCodec.dec_unique.
Print Assumptions TheoremsCodec.codec_unique.
Print Assumptions TheoremsCodec.C3_holds.
Print Assumptions TheoremsCodec.no_prefix.
Print Assumptions TheoremsCodec.sequences_c3.
Print Assumptions TheoremsCodec.concat_injective.
Print Assumptions TheoremsCodec.ends_refused.
Print Assumptions TheoremsCodec.sets_one_list.
Print Assumptions TheoremsCodec.manifest_refused.
Print Assumptions TheoremsCodec.page_refused.
Print Assumptions TheoremsCodec.damaged_item_refused.
Print Assumptions TheoremsCodec.damaged_skeleton_refused.
Print Assumptions TheoremsCodec.Lawful_over_holds.
Print Assumptions TheoremsCodec.primitives_lawful.
Print Assumptions TheoremsCodec.registry_sums.
Print Assumptions TheoremsObj.labels_distinct.
Print Assumptions TheoremsObj.C4_any_holds.
Print Assumptions TheoremsObj.C4_holds.
Print Assumptions TheoremsObj.Obj_holds.
Print Assumptions TheoremsObj.other_objects.
Print Assumptions TheoremsObj.Digest_holds.
Print Assumptions TheoremsObj.address_first.
Print Assumptions TheoremsOrder.be_order.
Print Assumptions TheoremsOrder.C5_holds.
Print Assumptions TheoremsOrder.zero_width.
Print Assumptions TheoremsOrder.C5_sets.
Print Assumptions TheoremsOrder.anchors_by_enc.
Print Assumptions TheoremsArea.area_text.
Print Assumptions TheoremsArea.area_policy.
Print Assumptions TheoremsArea.area_context.
Print Assumptions TheoremsArea.area_manifest.
Print Assumptions TheoremsArea.area_sk.
Print Assumptions TheoremsEnc.header_widths.
Print Assumptions TheoremsEnc.header_time.
Print Assumptions TheoremsEnc.header_enc.
Print Assumptions TheoremsEnc.list_widths.
Print Assumptions TheoremsEnc.list_enc.
Print Assumptions TheoremsEnc.unit_reduced.
Print Assumptions TheoremsEnc.kid_needed.
Print Assumptions TheoremsEnc.enc_by_facts.
Print Assumptions TheoremsEnc.enc_without_facts.
Print Assumptions TheoremsEnc.widths_exact.
Print Assumptions TheoremsEncQ.quote_text.
Print Assumptions TheoremsEncQ.quote_span.
Print Assumptions TheoremsEncQ.quote_time.
Print Assumptions TheoremsEncQ.quote_page.
Print Assumptions TheoremsEncQ.quote_enc.
Print Assumptions TheoremsEncQ.unit_reduced_trans.
Print Assumptions TheoremsEncQ.enc_by_trans.
Print Assumptions TheoremsEncQ.enc_without_trans.
Print Assumptions TheoremsEncT.trans_segs.
Print Assumptions TheoremsEncT.trans_time.
Print Assumptions TheoremsEncT.trans_enc.
Print Assumptions TheoremsEncT.unit_enc.
Print Assumptions TheoremsEncT.ENC3_holds.
Print Assumptions TheoremsEncT.ENC_holds.
Print Assumptions TheoremsEncT.codec_encparams.
Print Assumptions TheoremsEncT.codec_enc.
Print Assumptions TheoremsEncT.output_read.
Print Assumptions TheoremsExact.witness.
Print Assumptions TheoremsExact.quote_exact.
Print Assumptions TheoremsExact.pages_exact.
Print Assumptions TheoremsExact.quote_extremes.
Print Assumptions TheoremsExact.pages_extreme.
Print Assumptions ExamplesW11.ends.
Print Assumptions ExamplesW11.page_sets.
Print Assumptions ExamplesW11.manifest_sets.
Print Assumptions ExamplesW11.known_tags.
Print Assumptions ExamplesW11.other_tags.
Print Assumptions ExamplesW11.skeletons.
Print Assumptions ExamplesW11.borders.
Print Assumptions ExamplesW11.objects.
Print Assumptions ExamplesW11.digests.
Print Assumptions ExamplesW11.swapped_entries.
Print Assumptions ExamplesW11.repeated_anchor.
Print Assumptions ExamplesW11.damaged_items.
Print Assumptions ExamplesW11.order_255_256.
Print Assumptions ExamplesW11.order_last_bytes.
Print Assumptions ExamplesW11.order_pairs.
Print Assumptions ExamplesW11.order_used.
Print Assumptions ExamplesW11.order_width.
Print Assumptions ExamplesW11.order_anchors.
Print Assumptions ExamplesEnc.runs_out.
Print Assumptions ExamplesEnc.runs_enc.
Print Assumptions ExamplesEnc.runs_bytes.
Print Assumptions ExamplesEnc.kid_width.
Print Assumptions ExamplesEnc.kid_width_empty.
Print Assumptions ExamplesEncQ.quotes_out.
Print Assumptions ExamplesEncQ.quotes_enc.
Print Assumptions ExamplesEncQ.quotes_read.
Print Assumptions ExamplesEncQ.quote_bytes.
Print Assumptions ExamplesEncQ.pages_256.
Print Assumptions ExamplesEncQ.pages_0.
Print Assumptions ExamplesEncT.p_c_releases.
Print Assumptions ExamplesEncT.runs_t_out.
Print Assumptions ExamplesEncT.runs_t_enc.
Print Assumptions ExamplesEncT.trans_bytes.
Print Assumptions ExamplesEncT.target_width.
Print Assumptions ExamplesEncT.target_needed.
Print Assumptions ExamplesEncT.record_width.
Print Assumptions ExamplesEncT.prov_needed.
Print Assumptions ExamplesTypes.samples_enc.
Print Assumptions ExamplesTypes.samples_read.
Print Assumptions ExamplesTypes.enumerations_read.
Print Assumptions ExamplesTypes.numbers_refused.
Print Assumptions ExamplesTypes.text_lengths.
Print Assumptions ExamplesTypes.edges_read.
Print Assumptions ExamplesTypes.texts_refused.
Print Assumptions ExamplesTypes.greatest_scalar.
Print Assumptions ExamplesTypes.above_scalars.
Print Assumptions ExamplesTypes.sk1_listing.
Print Assumptions OmissionsW11.known_tag_needed.
Print Assumptions OmissionsW11.frame_needed.
Print Assumptions OmissionsW11.fits_needed.
Print Assumptions OmissionsW11.width_needed.
Print Assumptions OmissionsW11.width_needed_c4.
Print Assumptions OmissionsW11.width_needed_c5.
Print Assumptions OmissionsW11.valid_needed.
Print Assumptions OmissionsW11.order_needed.
